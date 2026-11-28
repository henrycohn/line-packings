module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1770_run : box17503_11_gram1754_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1754_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1754_right

private def box17503_11_gram1770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1754_right 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram1770_left : Option (Grid 11) := box17503_11_gram1770_leftRows.map Grid.ofRows
private theorem box17503_11_gram1770_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1754_right 0 0 1 8 (126722505192529) false = box17503_11_gram1770_left := by decide +kernel

private def box17503_11_gram1770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1754_right 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram1770_right : Option (Grid 11) := box17503_11_gram1770_rightRows.map Grid.ofRows
private theorem box17503_11_gram1770_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1754_right 0 0 1 8 (126722505192529) true = box17503_11_gram1770_right := by decide +kernel

private def box17503_11_gram1771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1770_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_11_gram1771_run0 : Option (Grid 11) := box17503_11_gram1771_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1771_run0_eq : (box17503_11_gram1770_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_11_gram1771_run0 := by decide +kernel

private theorem box17503_11_gram1771_run : box17503_11_gram1770_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_11_gram1771_run0 :=
  box17503_11_gram1771_run0_eq

private def box17503_11_gram1771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1771_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1771_left : Option (Grid 11) := box17503_11_gram1771_leftRows.map Grid.ofRows
private theorem box17503_11_gram1771_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1771_run0 0 0 1 10 (186899799350856) false = box17503_11_gram1771_left := by decide +kernel

private def box17503_11_gram1771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1771_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1771_right : Option (Grid 11) := box17503_11_gram1771_rightRows.map Grid.ofRows
private theorem box17503_11_gram1771_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1771_run0 0 0 1 10 (186899799350856) true = box17503_11_gram1771_right := by decide +kernel

private def box17503_11_gram1772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1771_left.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a0a28551a482a0a081))).map Grid.toRows)
private def box17503_11_gram1772_run0 : Option (Grid 11) := box17503_11_gram1772_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1772_run0_eq : (box17503_11_gram1771_left.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a0a28551a482a0a081)) = box17503_11_gram1772_run0 := by decide +kernel

private def box17503_11_gram1772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1772_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_11_gram1772_run8 : Option (Grid 11) := box17503_11_gram1772_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1772_run8_eq : (box17503_11_gram1772_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_11_gram1772_run8 := by decide +kernel

private theorem box17503_11_gram1772_run : box17503_11_gram1771_left.bind (run row17503Orientation.signs 9 0x82a0a28551a454a182a0a28551a482a0a081) = box17503_11_gram1772_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a28551a454a182a0a28551a482a0a081 box17503_11_gram1772_run0_eq (box17503_11_gram1772_run8_eq)

private def box17503_11_gram1772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1772_run8 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1772_left : Option (Grid 11) := box17503_11_gram1772_leftRows.map Grid.ofRows
private theorem box17503_11_gram1772_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1772_run8 0 0 8 10 (-62136645636466) false = box17503_11_gram1772_left := by decide +kernel

private def box17503_11_gram1772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1772_run8 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1772_right : Option (Grid 11) := box17503_11_gram1772_rightRows.map Grid.ofRows
private theorem box17503_11_gram1772_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1772_run8 0 0 8 10 (-62136645636466) true = box17503_11_gram1772_right := by decide +kernel

private def box17503_11_gram1773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1772_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a981a28591a484a1))).map Grid.toRows)
private def box17503_11_gram1773_run0 : Option (Grid 11) := box17503_11_gram1773_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1773_run0_eq : (box17503_11_gram1772_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a981a28591a484a1)) = box17503_11_gram1773_run0 := by decide +kernel

private theorem box17503_11_gram1773_run : box17503_11_gram1772_left.bind (run row17503Orientation.signs 7 0x91a4a98191a4a981a28591a484a1) = box17503_11_gram1773_run0 :=
  box17503_11_gram1773_run0_eq

private def box17503_11_gram1773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1773_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1773_left : Option (Grid 11) := box17503_11_gram1773_leftRows.map Grid.ofRows
private theorem box17503_11_gram1773_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1773_run0 0 0 1 8 (114613570270901) false = box17503_11_gram1773_left := by decide +kernel

private def box17503_11_gram1773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1773_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1773_right : Option (Grid 11) := box17503_11_gram1773_rightRows.map Grid.ofRows
private theorem box17503_11_gram1773_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1773_run0 0 0 1 8 (114613570270901) true = box17503_11_gram1773_right := by decide +kernel

private def box17503_11_gram1774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1773_left.bind (run row17503Orientation.signs 8 0x90a29052908192a8a2859285a9439381438184a082a0958050a891849084908384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1774_run0 : Option (Grid 11) := box17503_11_gram1774_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1774_run0_eq : (box17503_11_gram1773_left.bind (run row17503Orientation.signs 8 0x90a29052908192a8a2859285a9439381438184a082a0958050a891849084908384a140a1a3819381a0818031)) = box17503_11_gram1774_run0 := by decide +kernel

private def box17503_11_gram1774_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1774_run0.bind (run row17503Orientation.signs 8 0x90a29052908192a8a2859285a9439381438184a082a0958050a89184))).map Grid.toRows)
private def box17503_11_gram1774_run8 : Option (Grid 11) := box17503_11_gram1774_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1774_run8_eq : (box17503_11_gram1774_run0.bind (run row17503Orientation.signs 8 0x90a29052908192a8a2859285a9439381438184a082a0958050a89184)) = box17503_11_gram1774_run8 := by decide +kernel

private def box17503_11_gram1774_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1774_run8.bind (run row17503Orientation.signs 6 0x90a29052908192a8a2859285))).map Grid.toRows)
private def box17503_11_gram1774_run16 : Option (Grid 11) := box17503_11_gram1774_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1774_run16_eq : (box17503_11_gram1774_run8.bind (run row17503Orientation.signs 6 0x90a29052908192a8a2859285)) = box17503_11_gram1774_run16 := by decide +kernel

private theorem box17503_11_gram1774_run : box17503_11_gram1773_left.bind (run row17503Orientation.signs 22 0x90a29052908192a8a2859285a9439381438184a082a0958050a891849084908384a140a1a3819381a0818031) = box17503_11_gram1774_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90a29052908192a8a2859285a9439381438184a082a0958050a891849084908384a140a1a3819381a0818031 box17503_11_gram1774_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90a29052908192a8a2859285a9439381438184a082a0958050a89184 box17503_11_gram1774_run8_eq (box17503_11_gram1774_run16_eq))

def box17503_11_gram1774 : Tree 11 := .close 22 0x90a29052908192a8a2859285a9439381438184a082a0958050a891849084908384a140a1a3819381a0818031
private theorem box17503_11_gram1774_checked : box17503_11_gram1774.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1773_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1774_run (by decide +kernel)

private def box17503_11_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1773_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a981a381938143818031))).map Grid.toRows)
private def box17503_11_gram1775_run0 : Option (Grid 11) := box17503_11_gram1775_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1775_run0_eq : (box17503_11_gram1773_right.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a981a381938143818031)) = box17503_11_gram1775_run0 := by decide +kernel

private def box17503_11_gram1775_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1775_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a14381408182a093a853a851a8))).map Grid.toRows)
private def box17503_11_gram1775_run8 : Option (Grid 11) := box17503_11_gram1775_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1775_run8_eq : (box17503_11_gram1775_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a2859285a943954354a14381408182a093a853a851a8)) = box17503_11_gram1775_run8 := by decide +kernel

private def box17503_11_gram1775_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1775_run8.bind (run row17503Orientation.signs 7 0x43104098905292a8a2859285a943))).map Grid.toRows)
private def box17503_11_gram1775_run16 : Option (Grid 11) := box17503_11_gram1775_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1775_run16_eq : (box17503_11_gram1775_run8.bind (run row17503Orientation.signs 7 0x43104098905292a8a2859285a943)) = box17503_11_gram1775_run16 := by decide +kernel

private theorem box17503_11_gram1775_run : box17503_11_gram1773_right.bind (run row17503Orientation.signs 23 0x43104098905292a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a981a381938143818031) = box17503_11_gram1775_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x43104098905292a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a981a381938143818031 box17503_11_gram1775_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x43104098905292a8a2859285a943954354a14381408182a093a853a851a8 box17503_11_gram1775_run8_eq (box17503_11_gram1775_run16_eq))

def box17503_11_gram1775 : Tree 11 := .close 23 0x43104098905292a8a2859285a943954354a14381408182a093a853a851a850a8a94384a1a981a381938143818031
private theorem box17503_11_gram1775_checked : box17503_11_gram1775.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1773_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1775_run (by decide +kernel)

def box17503_11_gram1773 : Tree 11 := .split 7 0x91a4a98191a4a981a28591a484a1 1 8 (114613570270901) box17503_11_gram1774 box17503_11_gram1775
private theorem box17503_11_gram1773_checked : box17503_11_gram1773.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1772_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1773_run box17503_11_gram1773_left_eq box17503_11_gram1773_right_eq box17503_11_gram1774_checked box17503_11_gram1775_checked

private def box17503_11_gram1776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1772_right.bind (run row17503Orientation.signs 8 0xa28554a182a053a851a8a285918484a1a381a081))).map Grid.toRows)
private def box17503_11_gram1776_run0 : Option (Grid 11) := box17503_11_gram1776_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1776_run0_eq : (box17503_11_gram1772_right.bind (run row17503Orientation.signs 8 0xa28554a182a053a851a8a285918484a1a381a081)) = box17503_11_gram1776_run0 := by decide +kernel

private def box17503_11_gram1776_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1776_run0.bind (run row17503Orientation.signs 2 0xa28554a1))).map Grid.toRows)
private def box17503_11_gram1776_run8 : Option (Grid 11) := box17503_11_gram1776_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1776_run8_eq : (box17503_11_gram1776_run0.bind (run row17503Orientation.signs 2 0xa28554a1)) = box17503_11_gram1776_run8 := by decide +kernel

private theorem box17503_11_gram1776_run : box17503_11_gram1772_right.bind (run row17503Orientation.signs 10 0xa28554a182a053a851a8a285918484a1a381a081) = box17503_11_gram1776_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28554a182a053a851a8a285918484a1a381a081 box17503_11_gram1776_run0_eq (box17503_11_gram1776_run8_eq)

private def box17503_11_gram1776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1776_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1776_left : Option (Grid 11) := box17503_11_gram1776_leftRows.map Grid.ofRows
private theorem box17503_11_gram1776_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1776_run8 0 0 1 8 (114613570270901) false = box17503_11_gram1776_left := by decide +kernel

private def box17503_11_gram1776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1776_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1776_right : Option (Grid 11) := box17503_11_gram1776_rightRows.map Grid.ofRows
private theorem box17503_11_gram1776_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1776_run8 0 0 1 8 (114613570270901) true = box17503_11_gram1776_right := by decide +kernel

private def box17503_11_gram1777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1776_left.bind (run row17503Orientation.signs 8 0xa298a2859285829492a3a943954354a1a9819381438184a082a042a032a0431053a851a8429892859184954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1777_run0 : Option (Grid 11) := box17503_11_gram1777_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1777_run0_eq : (box17503_11_gram1776_left.bind (run row17503Orientation.signs 8 0xa298a2859285829492a3a943954354a1a9819381438184a082a042a032a0431053a851a8429892859184954384a140a1a38193814381a0818031)) = box17503_11_gram1777_run0 := by decide +kernel

private def box17503_11_gram1777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1777_run0.bind (run row17503Orientation.signs 8 0xa298a2859285829492a3a943954354a1a9819381438184a082a042a032a0431053a851a8429892859184))).map Grid.toRows)
private def box17503_11_gram1777_run8 : Option (Grid 11) := box17503_11_gram1777_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1777_run8_eq : (box17503_11_gram1777_run0.bind (run row17503Orientation.signs 8 0xa298a2859285829492a3a943954354a1a9819381438184a082a042a032a0431053a851a8429892859184)) = box17503_11_gram1777_run8 := by decide +kernel

private def box17503_11_gram1777_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1777_run8.bind (run row17503Orientation.signs 8 0xa298a2859285829492a3a943954354a1a9819381438184a082a0))).map Grid.toRows)
private def box17503_11_gram1777_run16 : Option (Grid 11) := box17503_11_gram1777_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1777_run16_eq : (box17503_11_gram1777_run8.bind (run row17503Orientation.signs 8 0xa298a2859285829492a3a943954354a1a9819381438184a082a0)) = box17503_11_gram1777_run16 := by decide +kernel

private def box17503_11_gram1777_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1777_run16.bind (run row17503Orientation.signs 5 0xa298a2859285829492a3))).map Grid.toRows)
private def box17503_11_gram1777_run24 : Option (Grid 11) := box17503_11_gram1777_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1777_run24_eq : (box17503_11_gram1777_run16.bind (run row17503Orientation.signs 5 0xa298a2859285829492a3)) = box17503_11_gram1777_run24 := by decide +kernel

private theorem box17503_11_gram1777_run : box17503_11_gram1776_left.bind (run row17503Orientation.signs 29 0xa298a2859285829492a3a943954354a1a9819381438184a082a042a032a0431053a851a8429892859184954384a140a1a38193814381a0818031) = box17503_11_gram1777_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa298a2859285829492a3a943954354a1a9819381438184a082a042a032a0431053a851a8429892859184954384a140a1a38193814381a0818031 box17503_11_gram1777_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa298a2859285829492a3a943954354a1a9819381438184a082a042a032a0431053a851a8429892859184 box17503_11_gram1777_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa298a2859285829492a3a943954354a1a9819381438184a082a0 box17503_11_gram1777_run16_eq (box17503_11_gram1777_run24_eq)))

def box17503_11_gram1777 : Tree 11 := .close 29 0xa298a2859285829492a3a943954354a1a9819381438184a082a042a032a0431053a851a8429892859184954384a140a1a38193814381a0818031
private theorem box17503_11_gram1777_checked : box17503_11_gram1777.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1776_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1777_run (by decide +kernel)

private def box17503_11_gram1778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1776_right.bind (run row17503Orientation.signs 8 0x809490a2905292a892a3a943a9819381438150a89184954384a140a1a38193814381))).map Grid.toRows)
private def box17503_11_gram1778_run0 : Option (Grid 11) := box17503_11_gram1778_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1778_run0_eq : (box17503_11_gram1776_right.bind (run row17503Orientation.signs 8 0x809490a2905292a892a3a943a9819381438150a89184954384a140a1a38193814381)) = box17503_11_gram1778_run0 := by decide +kernel

private def box17503_11_gram1778_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1778_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a892a3a943a98193814381))).map Grid.toRows)
private def box17503_11_gram1778_run8 : Option (Grid 11) := box17503_11_gram1778_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1778_run8_eq : (box17503_11_gram1778_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a892a3a943a98193814381)) = box17503_11_gram1778_run8 := by decide +kernel

private def box17503_11_gram1778_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1778_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_11_gram1778_run16 : Option (Grid 11) := box17503_11_gram1778_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1778_run16_eq : (box17503_11_gram1778_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_11_gram1778_run16 := by decide +kernel

private theorem box17503_11_gram1778_run : box17503_11_gram1776_right.bind (run row17503Orientation.signs 17 0x809490a2905292a892a3a943a9819381438150a89184954384a140a1a38193814381) = box17503_11_gram1778_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a892a3a943a9819381438150a89184954384a140a1a38193814381 box17503_11_gram1778_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a892a3a943a98193814381 box17503_11_gram1778_run8_eq (box17503_11_gram1778_run16_eq))

def box17503_11_gram1778 : Tree 11 := .close 17 0x809490a2905292a892a3a943a9819381438150a89184954384a140a1a38193814381
private theorem box17503_11_gram1778_checked : box17503_11_gram1778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1776_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1778_run (by decide +kernel)

def box17503_11_gram1776 : Tree 11 := .split 10 0xa28554a182a053a851a8a285918484a1a381a081 1 8 (114613570270901) box17503_11_gram1777 box17503_11_gram1778
private theorem box17503_11_gram1776_checked : box17503_11_gram1776.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1772_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1776_run box17503_11_gram1776_left_eq box17503_11_gram1776_right_eq box17503_11_gram1777_checked box17503_11_gram1778_checked

def box17503_11_gram1772 : Tree 11 := .split 9 0x82a0a28551a454a182a0a28551a482a0a081 8 10 (-62136645636466) box17503_11_gram1773 box17503_11_gram1776
private theorem box17503_11_gram1772_checked : box17503_11_gram1772.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1771_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1772_run box17503_11_gram1772_left_eq box17503_11_gram1772_right_eq box17503_11_gram1773_checked box17503_11_gram1776_checked

private def box17503_11_gram1779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1771_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a482a040a1a271a041a031))).map Grid.toRows)
private def box17503_11_gram1779_run0 : Option (Grid 11) := box17503_11_gram1779_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1779_run0_eq : (box17503_11_gram1771_right.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28551a482a040a1a271a041a031)) = box17503_11_gram1779_run0 := by decide +kernel

private def box17503_11_gram1779_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1779_run0.bind (run row17503Orientation.signs 2 0x82a0a285))).map Grid.toRows)
private def box17503_11_gram1779_run8 : Option (Grid 11) := box17503_11_gram1779_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1779_run8_eq : (box17503_11_gram1779_run0.bind (run row17503Orientation.signs 2 0x82a0a285)) = box17503_11_gram1779_run8 := by decide +kernel

private theorem box17503_11_gram1779_run : box17503_11_gram1771_right.bind (run row17503Orientation.signs 10 0x82a0a28582a0a28551a482a040a1a271a041a031) = box17503_11_gram1779_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a0a28582a0a28551a482a040a1a271a041a031 box17503_11_gram1779_run0_eq (box17503_11_gram1779_run8_eq)

private def box17503_11_gram1779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1779_run8 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1779_left : Option (Grid 11) := box17503_11_gram1779_leftRows.map Grid.ofRows
private theorem box17503_11_gram1779_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1779_run8 0 0 8 10 (-62136645636466) false = box17503_11_gram1779_left := by decide +kernel

private def box17503_11_gram1779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1779_run8 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1779_right : Option (Grid 11) := box17503_11_gram1779_rightRows.map Grid.ofRows
private theorem box17503_11_gram1779_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1779_run8 0 0 8 10 (-62136645636466) true = box17503_11_gram1779_right := by decide +kernel

private def box17503_11_gram1780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1779_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a9816480321053a886a791a487a3605254a1a981a37121a050a8a28591a4718387a184a1a981))).map Grid.toRows)
private def box17503_11_gram1780_run0 : Option (Grid 11) := box17503_11_gram1780_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1780_run0_eq : (box17503_11_gram1779_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a9816480321053a886a791a487a3605254a1a981a37121a050a8a28591a4718387a184a1a981)) = box17503_11_gram1780_run0 := by decide +kernel

private def box17503_11_gram1780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1780_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a9816480321053a886a791a487a3605254a1a981a371))).map Grid.toRows)
private def box17503_11_gram1780_run8 : Option (Grid 11) := box17503_11_gram1780_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1780_run8_eq : (box17503_11_gram1780_run0.bind (run row17503Orientation.signs 8 0x91a4a98191a4a9816480321053a886a791a487a3605254a1a981a371)) = box17503_11_gram1780_run8 := by decide +kernel

private def box17503_11_gram1780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1780_run8.bind (run row17503Orientation.signs 6 0x91a4a98191a4a98164803210))).map Grid.toRows)
private def box17503_11_gram1780_run16 : Option (Grid 11) := box17503_11_gram1780_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1780_run16_eq : (box17503_11_gram1780_run8.bind (run row17503Orientation.signs 6 0x91a4a98191a4a98164803210)) = box17503_11_gram1780_run16 := by decide +kernel

private theorem box17503_11_gram1780_run : box17503_11_gram1779_left.bind (run row17503Orientation.signs 22 0x91a4a98191a4a9816480321053a886a791a487a3605254a1a981a37121a050a8a28591a4718387a184a1a981) = box17503_11_gram1780_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x91a4a98191a4a9816480321053a886a791a487a3605254a1a981a37121a050a8a28591a4718387a184a1a981 box17503_11_gram1780_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x91a4a98191a4a9816480321053a886a791a487a3605254a1a981a371 box17503_11_gram1780_run8_eq (box17503_11_gram1780_run16_eq))

private def box17503_11_gram1780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1780_run16 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1780_left : Option (Grid 11) := box17503_11_gram1780_leftRows.map Grid.ofRows
private theorem box17503_11_gram1780_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1780_run16 0 0 1 8 (114613570270901) false = box17503_11_gram1780_left := by decide +kernel

private def box17503_11_gram1780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1780_run16 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1780_right : Option (Grid 11) := box17503_11_gram1780_rightRows.map Grid.ofRows
private theorem box17503_11_gram1780_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1780_run16 0 0 1 8 (114613570270901) true = box17503_11_gram1780_right := by decide +kernel

private def box17503_11_gram1781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1780_left.bind (run row17503Orientation.signs 8 0x80949062605240525042408142a050a84296608454a392a39083a94384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1781_run0 : Option (Grid 11) := box17503_11_gram1781_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1781_run0_eq : (box17503_11_gram1780_left.bind (run row17503Orientation.signs 8 0x80949062605240525042408142a050a84296608454a392a39083a94384a140a1a38193814381a0818031)) = box17503_11_gram1781_run0 := by decide +kernel

private def box17503_11_gram1781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1781_run0.bind (run row17503Orientation.signs 8 0x80949062605240525042408142a050a84296608454a392a39083))).map Grid.toRows)
private def box17503_11_gram1781_run8 : Option (Grid 11) := box17503_11_gram1781_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1781_run8_eq : (box17503_11_gram1781_run0.bind (run row17503Orientation.signs 8 0x80949062605240525042408142a050a84296608454a392a39083)) = box17503_11_gram1781_run8 := by decide +kernel

private def box17503_11_gram1781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1781_run8.bind (run row17503Orientation.signs 5 0x80949062605240525042))).map Grid.toRows)
private def box17503_11_gram1781_run16 : Option (Grid 11) := box17503_11_gram1781_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1781_run16_eq : (box17503_11_gram1781_run8.bind (run row17503Orientation.signs 5 0x80949062605240525042)) = box17503_11_gram1781_run16 := by decide +kernel

private theorem box17503_11_gram1781_run : box17503_11_gram1780_left.bind (run row17503Orientation.signs 21 0x80949062605240525042408142a050a84296608454a392a39083a94384a140a1a38193814381a0818031) = box17503_11_gram1781_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x80949062605240525042408142a050a84296608454a392a39083a94384a140a1a38193814381a0818031 box17503_11_gram1781_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x80949062605240525042408142a050a84296608454a392a39083 box17503_11_gram1781_run8_eq (box17503_11_gram1781_run16_eq))

def box17503_11_gram1781 : Tree 11 := .close 21 0x80949062605240525042408142a050a84296608454a392a39083a94384a140a1a38193814381a0818031
private theorem box17503_11_gram1781_checked : box17503_11_gram1781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1780_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1781_run (by decide +kernel)

private def box17503_11_gram1782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1780_right.bind (run row17503Orientation.signs 8 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1782_run0 : Option (Grid 11) := box17503_11_gram1782_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1782_run0_eq : (box17503_11_gram1780_right.bind (run row17503Orientation.signs 8 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031)) = box17503_11_gram1782_run0 := by decide +kernel

private def box17503_11_gram1782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1782_run0.bind (run row17503Orientation.signs 6 0x5042408142a050a8429654a3))).map Grid.toRows)
private def box17503_11_gram1782_run8 : Option (Grid 11) := box17503_11_gram1782_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1782_run8_eq : (box17503_11_gram1782_run0.bind (run row17503Orientation.signs 6 0x5042408142a050a8429654a3)) = box17503_11_gram1782_run8 := by decide +kernel

private theorem box17503_11_gram1782_run : box17503_11_gram1780_right.bind (run row17503Orientation.signs 14 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031) = box17503_11_gram1782_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031 box17503_11_gram1782_run0_eq (box17503_11_gram1782_run8_eq)

def box17503_11_gram1782 : Tree 11 := .close 14 0x5042408142a050a8429654a392a3a94384a1a38193814381a0818031
private theorem box17503_11_gram1782_checked : box17503_11_gram1782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1780_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1782_run (by decide +kernel)

def box17503_11_gram1780 : Tree 11 := .split 22 0x91a4a98191a4a9816480321053a886a791a487a3605254a1a981a37121a050a8a28591a4718387a184a1a981 1 8 (114613570270901) box17503_11_gram1781 box17503_11_gram1782
private theorem box17503_11_gram1780_checked : box17503_11_gram1780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1779_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1780_run box17503_11_gram1780_left_eq box17503_11_gram1780_right_eq box17503_11_gram1781_checked box17503_11_gram1782_checked

private def box17503_11_gram1783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1779_right.bind (run row17503Orientation.signs 6 0x87a36052a31050a8a285a081))).map Grid.toRows)
private def box17503_11_gram1783_run0 : Option (Grid 11) := box17503_11_gram1783_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1783_run0_eq : (box17503_11_gram1779_right.bind (run row17503Orientation.signs 6 0x87a36052a31050a8a285a081)) = box17503_11_gram1783_run0 := by decide +kernel

private theorem box17503_11_gram1783_run : box17503_11_gram1779_right.bind (run row17503Orientation.signs 6 0x87a36052a31050a8a285a081) = box17503_11_gram1783_run0 :=
  box17503_11_gram1783_run0_eq

private def box17503_11_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1783_run0 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram1783_left : Option (Grid 11) := box17503_11_gram1783_leftRows.map Grid.ofRows
private theorem box17503_11_gram1783_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1783_run0 0 0 1 8 (114613570270901) false = box17503_11_gram1783_left := by decide +kernel

private def box17503_11_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1783_run0 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram1783_right : Option (Grid 11) := box17503_11_gram1783_rightRows.map Grid.ofRows
private theorem box17503_11_gram1783_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1783_run0 0 0 1 8 (114613570270901) true = box17503_11_gram1783_right := by decide +kernel

private def box17503_11_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1783_left.bind (run row17503Orientation.signs 8 0x3241213032a993a84298a285928595a3a943a9819381438184a082a032a0431053a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_11_gram1784_run0 : Option (Grid 11) := box17503_11_gram1784_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1784_run0_eq : (box17503_11_gram1783_left.bind (run row17503Orientation.signs 8 0x3241213032a993a84298a285928595a3a943a9819381438184a082a032a0431053a8918484a140a1a381a0818031)) = box17503_11_gram1784_run0 := by decide +kernel

private def box17503_11_gram1784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1784_run0.bind (run row17503Orientation.signs 8 0x3241213032a993a84298a285928595a3a943a9819381438184a082a032a0))).map Grid.toRows)
private def box17503_11_gram1784_run8 : Option (Grid 11) := box17503_11_gram1784_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1784_run8_eq : (box17503_11_gram1784_run0.bind (run row17503Orientation.signs 8 0x3241213032a993a84298a285928595a3a943a9819381438184a082a032a0)) = box17503_11_gram1784_run8 := by decide +kernel

private def box17503_11_gram1784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1784_run8.bind (run row17503Orientation.signs 7 0x3241213032a993a84298a2859285))).map Grid.toRows)
private def box17503_11_gram1784_run16 : Option (Grid 11) := box17503_11_gram1784_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1784_run16_eq : (box17503_11_gram1784_run8.bind (run row17503Orientation.signs 7 0x3241213032a993a84298a2859285)) = box17503_11_gram1784_run16 := by decide +kernel

private theorem box17503_11_gram1784_run : box17503_11_gram1783_left.bind (run row17503Orientation.signs 23 0x3241213032a993a84298a285928595a3a943a9819381438184a082a032a0431053a8918484a140a1a381a0818031) = box17503_11_gram1784_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x3241213032a993a84298a285928595a3a943a9819381438184a082a032a0431053a8918484a140a1a381a0818031 box17503_11_gram1784_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x3241213032a993a84298a285928595a3a943a9819381438184a082a032a0 box17503_11_gram1784_run8_eq (box17503_11_gram1784_run16_eq))

def box17503_11_gram1784 : Tree 11 := .close 23 0x3241213032a993a84298a285928595a3a943a9819381438184a082a032a0431053a8918484a140a1a381a0818031
private theorem box17503_11_gram1784_checked : box17503_11_gram1784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1783_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1784_run (by decide +kernel)

private def box17503_11_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1783_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a943a981938143814081a37182a0648053a886a79184718387a184a140a18031))).map Grid.toRows)
private def box17503_11_gram1785_run0 : Option (Grid 11) := box17503_11_gram1785_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1785_run0_eq : (box17503_11_gram1783_right.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a943a981938143814081a37182a0648053a886a79184718387a184a140a18031)) = box17503_11_gram1785_run0 := by decide +kernel

private def box17503_11_gram1785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1785_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a943a981938143814081a37182a06480))).map Grid.toRows)
private def box17503_11_gram1785_run8 : Option (Grid 11) := box17503_11_gram1785_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1785_run8_eq : (box17503_11_gram1785_run0.bind (run row17503Orientation.signs 8 0x432032a993a84296a285928595a3a943a981938143814081a37182a06480)) = box17503_11_gram1785_run8 := by decide +kernel

private def box17503_11_gram1785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1785_run8.bind (run row17503Orientation.signs 7 0x432032a993a84296a285928595a3))).map Grid.toRows)
private def box17503_11_gram1785_run16 : Option (Grid 11) := box17503_11_gram1785_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1785_run16_eq : (box17503_11_gram1785_run8.bind (run row17503Orientation.signs 7 0x432032a993a84296a285928595a3)) = box17503_11_gram1785_run16 := by decide +kernel

private theorem box17503_11_gram1785_run : box17503_11_gram1783_right.bind (run row17503Orientation.signs 23 0x432032a993a84296a285928595a3a943a981938143814081a37182a0648053a886a79184718387a184a140a18031) = box17503_11_gram1785_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x432032a993a84296a285928595a3a943a981938143814081a37182a0648053a886a79184718387a184a140a18031 box17503_11_gram1785_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x432032a993a84296a285928595a3a943a981938143814081a37182a06480 box17503_11_gram1785_run8_eq (box17503_11_gram1785_run16_eq))

def box17503_11_gram1785 : Tree 11 := .close 23 0x432032a993a84296a285928595a3a943a981938143814081a37182a0648053a886a79184718387a184a140a18031
private theorem box17503_11_gram1785_checked : box17503_11_gram1785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1783_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1785_run (by decide +kernel)

def box17503_11_gram1783 : Tree 11 := .split 6 0x87a36052a31050a8a285a081 1 8 (114613570270901) box17503_11_gram1784 box17503_11_gram1785
private theorem box17503_11_gram1783_checked : box17503_11_gram1783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1779_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1783_run box17503_11_gram1783_left_eq box17503_11_gram1783_right_eq box17503_11_gram1784_checked box17503_11_gram1785_checked

def box17503_11_gram1779 : Tree 11 := .split 10 0x82a0a28582a0a28551a482a040a1a271a041a031 8 10 (-62136645636466) box17503_11_gram1780 box17503_11_gram1783
private theorem box17503_11_gram1779_checked : box17503_11_gram1779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1771_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1779_run box17503_11_gram1779_left_eq box17503_11_gram1779_right_eq box17503_11_gram1780_checked box17503_11_gram1783_checked

def box17503_11_gram1771 : Tree 11 := .split 1 0x8031 1 10 (186899799350856) box17503_11_gram1772 box17503_11_gram1779
private theorem box17503_11_gram1771_checked : box17503_11_gram1771.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1770_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1771_run box17503_11_gram1771_left_eq box17503_11_gram1771_right_eq box17503_11_gram1772_checked box17503_11_gram1779_checked

private def box17503_11_gram1786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1770_right.bind (run row17503Orientation.signs 3 0x51a851a48031))).map Grid.toRows)
private def box17503_11_gram1786_run0 : Option (Grid 11) := box17503_11_gram1786_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1786_run0_eq : (box17503_11_gram1770_right.bind (run row17503Orientation.signs 3 0x51a851a48031)) = box17503_11_gram1786_run0 := by decide +kernel

private theorem box17503_11_gram1786_run : box17503_11_gram1770_right.bind (run row17503Orientation.signs 3 0x51a851a48031) = box17503_11_gram1786_run0 :=
  box17503_11_gram1786_run0_eq

private def box17503_11_gram1786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1786_run0 0 0 1 10 (186899799350856) false).map Grid.toRows)
private def box17503_11_gram1786_left : Option (Grid 11) := box17503_11_gram1786_leftRows.map Grid.ofRows
private theorem box17503_11_gram1786_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1786_run0 0 0 1 10 (186899799350856) false = box17503_11_gram1786_left := by decide +kernel

private def box17503_11_gram1786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1786_run0 0 0 1 10 (186899799350856) true).map Grid.toRows)
private def box17503_11_gram1786_right : Option (Grid 11) := box17503_11_gram1786_rightRows.map Grid.ofRows
private theorem box17503_11_gram1786_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1786_run0 0 0 1 10 (186899799350856) true = box17503_11_gram1786_right := by decide +kernel

private def box17503_11_gram1787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1786_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a44381a37151a8718387a184a154a140a1a031))).map Grid.toRows)
private def box17503_11_gram1787_run0 : Option (Grid 11) := box17503_11_gram1787_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1787_run0_eq : (box17503_11_gram1786_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a44381a37151a8718387a184a154a140a1a031)) = box17503_11_gram1787_run0 := by decide +kernel

private def box17503_11_gram1787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1787_run0.bind (run row17503Orientation.signs 6 0x51a454a151a454a151a44381))).map Grid.toRows)
private def box17503_11_gram1787_run8 : Option (Grid 11) := box17503_11_gram1787_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1787_run8_eq : (box17503_11_gram1787_run0.bind (run row17503Orientation.signs 6 0x51a454a151a454a151a44381)) = box17503_11_gram1787_run8 := by decide +kernel

private theorem box17503_11_gram1787_run : box17503_11_gram1786_left.bind (run row17503Orientation.signs 14 0x51a454a151a454a151a44381a37151a8718387a184a154a140a1a031) = box17503_11_gram1787_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a454a151a454a151a44381a37151a8718387a184a154a140a1a031 box17503_11_gram1787_run0_eq (box17503_11_gram1787_run8_eq)

private def box17503_11_gram1787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1787_run8 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1787_left : Option (Grid 11) := box17503_11_gram1787_leftRows.map Grid.ofRows
private theorem box17503_11_gram1787_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1787_run8 0 0 8 10 (-62136645636466) false = box17503_11_gram1787_left := by decide +kernel

private def box17503_11_gram1787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1787_run8 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1787_right : Option (Grid 11) := box17503_11_gram1787_rightRows.map Grid.ofRows
private theorem box17503_11_gram1787_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1787_run8 0 0 8 10 (-62136645636466) true = box17503_11_gram1787_right := by decide +kernel

private def box17503_11_gram1788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1787_left.bind (run row17503Orientation.signs 8 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a193814381a371a941903184a091a851a850a891a4718387a184a150a19381a081))).map Grid.toRows)
private def box17503_11_gram1788_run0 : Option (Grid 11) := box17503_11_gram1788_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1788_run0_eq : (box17503_11_gram1787_left.bind (run row17503Orientation.signs 8 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a193814381a371a941903184a091a851a850a891a4718387a184a150a19381a081)) = box17503_11_gram1788_run0 := by decide +kernel

private def box17503_11_gram1788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1788_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a193814381a371a941903184a091a851a8))).map Grid.toRows)
private def box17503_11_gram1788_run8 : Option (Grid 11) := box17503_11_gram1788_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1788_run8_eq : (box17503_11_gram1788_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a193814381a371a941903184a091a851a8)) = box17503_11_gram1788_run8 := by decide +kernel

private def box17503_11_gram1788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1788_run8.bind (run row17503Orientation.signs 8 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a1))).map Grid.toRows)
private def box17503_11_gram1788_run16 : Option (Grid 11) := box17503_11_gram1788_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1788_run16_eq : (box17503_11_gram1788_run8.bind (run row17503Orientation.signs 8 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a1)) = box17503_11_gram1788_run16 := by decide +kernel

private def box17503_11_gram1788_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1788_run16.bind (run row17503Orientation.signs 8 0x93a8a94393a884a3a3717183a9439543))).map Grid.toRows)
private def box17503_11_gram1788_run24 : Option (Grid 11) := box17503_11_gram1788_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1788_run24_eq : (box17503_11_gram1788_run16.bind (run row17503Orientation.signs 8 0x93a8a94393a884a3a3717183a9439543)) = box17503_11_gram1788_run24 := by decide +kernel

private theorem box17503_11_gram1788_run : box17503_11_gram1787_left.bind (run row17503Orientation.signs 32 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a193814381a371a941903184a091a851a850a891a4718387a184a150a19381a081) = box17503_11_gram1788_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a193814381a371a941903184a091a851a850a891a4718387a184a150a19381a081 box17503_11_gram1788_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a193814381a371a941903184a091a851a8 box17503_11_gram1788_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a1 box17503_11_gram1788_run16_eq (box17503_11_gram1788_run24_eq)))

private def box17503_11_gram1788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1788_run24 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1788_left : Option (Grid 11) := box17503_11_gram1788_leftRows.map Grid.ofRows
private theorem box17503_11_gram1788_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1788_run24 0 0 1 8 (138831440114157) false = box17503_11_gram1788_left := by decide +kernel

private def box17503_11_gram1788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1788_run24 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1788_right : Option (Grid 11) := box17503_11_gram1788_rightRows.map Grid.ofRows
private theorem box17503_11_gram1788_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1788_run24 0 0 1 8 (138831440114157) true = box17503_11_gram1788_right := by decide +kernel

private def box17503_11_gram1789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1788_left.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a9439052438140819271a2519231215095a893a851a890a850a891a4a94384a197814381a0818031))).map Grid.toRows)
private def box17503_11_gram1789_run0 : Option (Grid 11) := box17503_11_gram1789_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1789_run0_eq : (box17503_11_gram1788_left.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a9439052438140819271a2519231215095a893a851a890a850a891a4a94384a197814381a0818031)) = box17503_11_gram1789_run0 := by decide +kernel

private def box17503_11_gram1789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1789_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a9439052438140819271a2519231215095a893a851a890a8))).map Grid.toRows)
private def box17503_11_gram1789_run8 : Option (Grid 11) := box17503_11_gram1789_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1789_run8_eq : (box17503_11_gram1789_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a9439052438140819271a2519231215095a893a851a890a8)) = box17503_11_gram1789_run8 := by decide +kernel

private def box17503_11_gram1789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1789_run8.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a943905243814081))).map Grid.toRows)
private def box17503_11_gram1789_run16 : Option (Grid 11) := box17503_11_gram1789_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1789_run16_eq : (box17503_11_gram1789_run8.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a943905243814081)) = box17503_11_gram1789_run16 := by decide +kernel

private def box17503_11_gram1789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1789_run16.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a943438182a0))).map Grid.toRows)
private def box17503_11_gram1789_run24 : Option (Grid 11) := box17503_11_gram1789_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1789_run24_eq : (box17503_11_gram1789_run16.bind (run row17503Orientation.signs 8 0x312032a993a821988295a285928591a4a943438182a0)) = box17503_11_gram1789_run24 := by decide +kernel

private def box17503_11_gram1789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1789_run24.bind (run row17503Orientation.signs 3 0x312032a993a8))).map Grid.toRows)
private def box17503_11_gram1789_run32 : Option (Grid 11) := box17503_11_gram1789_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1789_run32_eq : (box17503_11_gram1789_run24.bind (run row17503Orientation.signs 3 0x312032a993a8)) = box17503_11_gram1789_run32 := by decide +kernel

private theorem box17503_11_gram1789_run : box17503_11_gram1788_left.bind (run row17503Orientation.signs 35 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a9439052438140819271a2519231215095a893a851a890a850a891a4a94384a197814381a0818031) = box17503_11_gram1789_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a9439052438140819271a2519231215095a893a851a890a850a891a4a94384a197814381a0818031 box17503_11_gram1789_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a9439052438140819271a2519231215095a893a851a890a8 box17503_11_gram1789_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a943905243814081 box17503_11_gram1789_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a993a821988295a285928591a4a943438182a0 box17503_11_gram1789_run24_eq (box17503_11_gram1789_run32_eq))))

def box17503_11_gram1789 : Tree 11 := .close 35 0x312032a993a821988295a285928591a4a943438182a08490918095a893a8a9439052438140819271a2519231215095a893a851a890a850a891a4a94384a197814381a0818031
private theorem box17503_11_gram1789_checked : box17503_11_gram1789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1788_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1789_run (by decide +kernel)

private def box17503_11_gram1790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1788_right.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a851a890a850a886a791a451a484a354a37183a94387a184a140a14381a0818031))).map Grid.toRows)
private def box17503_11_gram1790_run0 : Option (Grid 11) := box17503_11_gram1790_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1790_run0_eq : (box17503_11_gram1788_right.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a851a890a850a886a791a451a484a354a37183a94387a184a140a14381a0818031)) = box17503_11_gram1790_run0 := by decide +kernel

private def box17503_11_gram1790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1790_run0.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a851a890a850a886a791a451a484a354a3))).map Grid.toRows)
private def box17503_11_gram1790_run8 : Option (Grid 11) := box17503_11_gram1790_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1790_run8_eq : (box17503_11_gram1790_run0.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a851a890a850a886a791a451a484a354a3)) = box17503_11_gram1790_run8 := by decide +kernel

private def box17503_11_gram1790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1790_run8.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a8))).map Grid.toRows)
private def box17503_11_gram1790_run16 : Option (Grid 11) := box17503_11_gram1790_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1790_run16_eq : (box17503_11_gram1790_run8.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a8)) = box17503_11_gram1790_run16 := by decide +kernel

private def box17503_11_gram1790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1790_run16.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251))).map Grid.toRows)
private def box17503_11_gram1790_run24 : Option (Grid 11) := box17503_11_gram1790_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1790_run24_eq : (box17503_11_gram1790_run16.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251)) = box17503_11_gram1790_run24 := by decide +kernel

private def box17503_11_gram1790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1790_run24.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295))).map Grid.toRows)
private def box17503_11_gram1790_run32 : Option (Grid 11) := box17503_11_gram1790_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1790_run32_eq : (box17503_11_gram1790_run24.bind (run row17503Orientation.signs 8 0xa291a2419231a921a28091802180a24082403240213042968295)) = box17503_11_gram1790_run32 := by decide +kernel

private def box17503_11_gram1790_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1790_run32.bind (run row17503Orientation.signs 5 0xa291a2419231a921a280))).map Grid.toRows)
private def box17503_11_gram1790_run40 : Option (Grid 11) := box17503_11_gram1790_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1790_run40_eq : (box17503_11_gram1790_run32.bind (run row17503Orientation.signs 5 0xa291a2419231a921a280)) = box17503_11_gram1790_run40 := by decide +kernel

private theorem box17503_11_gram1790_run : box17503_11_gram1788_right.bind (run row17503Orientation.signs 45 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a851a890a850a886a791a451a484a354a37183a94387a184a140a14381a0818031) = box17503_11_gram1790_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a851a890a850a886a791a451a484a354a37183a94387a184a140a14381a0818031 box17503_11_gram1790_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a851a890a850a886a791a451a484a354a3 box17503_11_gram1790_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a8 box17503_11_gram1790_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251 box17503_11_gram1790_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa291a2419231a921a28091802180a24082403240213042968295 box17503_11_gram1790_run32_eq (box17503_11_gram1790_run40_eq)))))

def box17503_11_gram1790 : Tree 11 := .close 45 0xa291a2419231a921a28091802180a24082403240213042968295329591a4a94390524381a3719271a251725142516480215097a895a875a893a851a890a850a886a791a451a484a354a37183a94387a184a140a14381a0818031
private theorem box17503_11_gram1790_checked : box17503_11_gram1790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1788_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1790_run (by decide +kernel)

def box17503_11_gram1788 : Tree 11 := .split 32 0x93a8a94393a884a3a3717183a9439543438193a853a887a384a3a943605254a193814381a371a941903184a091a851a850a891a4718387a184a150a19381a081 1 8 (138831440114157) box17503_11_gram1789 box17503_11_gram1790
private theorem box17503_11_gram1788_checked : box17503_11_gram1788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1787_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1788_run box17503_11_gram1788_left_eq box17503_11_gram1788_right_eq box17503_11_gram1789_checked box17503_11_gram1790_checked

private def box17503_11_gram1791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1787_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a98153a891a891a484a0))).map Grid.toRows)
private def box17503_11_gram1791_run0 : Option (Grid 11) := box17503_11_gram1791_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1791_run0_eq : (box17503_11_gram1787_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a98153a891a891a484a0)) = box17503_11_gram1791_run0 := by decide +kernel

private theorem box17503_11_gram1791_run : box17503_11_gram1787_right.bind (run row17503Orientation.signs 8 0x91a4504354a1a98153a891a891a484a0) = box17503_11_gram1791_run0 :=
  box17503_11_gram1791_run0_eq

private def box17503_11_gram1791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1791_run0 0 0 1 8 (138831440114157) false).map Grid.toRows)
private def box17503_11_gram1791_left : Option (Grid 11) := box17503_11_gram1791_leftRows.map Grid.ofRows
private theorem box17503_11_gram1791_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1791_run0 0 0 1 8 (138831440114157) false = box17503_11_gram1791_left := by decide +kernel

private def box17503_11_gram1791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1791_run0 0 0 1 8 (138831440114157) true).map Grid.toRows)
private def box17503_11_gram1791_right : Option (Grid 11) := box17503_11_gram1791_rightRows.map Grid.ofRows
private theorem box17503_11_gram1791_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1791_run0 0 0 1 8 (138831440114157) true = box17503_11_gram1791_right := by decide +kernel

private def box17503_11_gram1792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1791_left.bind (run row17503Orientation.signs 8 0x431040989052928582a095a8a943954354a143814081a251215093a851a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1792_run0 : Option (Grid 11) := box17503_11_gram1792_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1792_run0_eq : (box17503_11_gram1791_left.bind (run row17503Orientation.signs 8 0x431040989052928582a095a8a943954354a143814081a251215093a851a850a8a94384a1a981a38193814381a0818031)) = box17503_11_gram1792_run0 := by decide +kernel

private def box17503_11_gram1792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1792_run0.bind (run row17503Orientation.signs 8 0x431040989052928582a095a8a943954354a143814081a251215093a851a850a8))).map Grid.toRows)
private def box17503_11_gram1792_run8 : Option (Grid 11) := box17503_11_gram1792_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1792_run8_eq : (box17503_11_gram1792_run0.bind (run row17503Orientation.signs 8 0x431040989052928582a095a8a943954354a143814081a251215093a851a850a8)) = box17503_11_gram1792_run8 := by decide +kernel

private def box17503_11_gram1792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1792_run8.bind (run row17503Orientation.signs 8 0x431040989052928582a095a8a9439543))).map Grid.toRows)
private def box17503_11_gram1792_run16 : Option (Grid 11) := box17503_11_gram1792_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1792_run16_eq : (box17503_11_gram1792_run8.bind (run row17503Orientation.signs 8 0x431040989052928582a095a8a9439543)) = box17503_11_gram1792_run16 := by decide +kernel

private theorem box17503_11_gram1792_run : box17503_11_gram1791_left.bind (run row17503Orientation.signs 24 0x431040989052928582a095a8a943954354a143814081a251215093a851a850a8a94384a1a981a38193814381a0818031) = box17503_11_gram1792_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x431040989052928582a095a8a943954354a143814081a251215093a851a850a8a94384a1a981a38193814381a0818031 box17503_11_gram1792_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x431040989052928582a095a8a943954354a143814081a251215093a851a850a8 box17503_11_gram1792_run8_eq (box17503_11_gram1792_run16_eq))

def box17503_11_gram1792 : Tree 11 := .close 24 0x431040989052928582a095a8a943954354a143814081a251215093a851a850a8a94384a1a981a38193814381a0818031
private theorem box17503_11_gram1792_checked : box17503_11_gram1792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1791_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1792_run (by decide +kernel)

private def box17503_11_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1791_right.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a851a850a891a451a487a354a37183a94387a184a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_11_gram1793_run0 : Option (Grid 11) := box17503_11_gram1793_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1793_run0_eq : (box17503_11_gram1791_right.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a851a850a891a451a487a354a37183a94387a184a1a981a38193814381a0818031)) = box17503_11_gram1793_run0 := by decide +kernel

private def box17503_11_gram1793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1793_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a851a850a891a451a487a354a37183a943))).map Grid.toRows)
private def box17503_11_gram1793_run8 : Option (Grid 11) := box17503_11_gram1793_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1793_run8_eq : (box17503_11_gram1793_run0.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a851a850a891a451a487a354a37183a943)) = box17503_11_gram1793_run8 := by decide +kernel

private def box17503_11_gram1793_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1793_run8.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a8))).map Grid.toRows)
private def box17503_11_gram1793_run16 : Option (Grid 11) := box17503_11_gram1793_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1793_run16_eq : (box17503_11_gram1793_run8.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a8)) = box17503_11_gram1793_run16 := by decide +kernel

private def box17503_11_gram1793_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1793_run16.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a9439781))).map Grid.toRows)
private def box17503_11_gram1793_run24 : Option (Grid 11) := box17503_11_gram1793_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1793_run24_eq : (box17503_11_gram1793_run16.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a9439781)) = box17503_11_gram1793_run24 := by decide +kernel

private def box17503_11_gram1793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1793_run24.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a8))).map Grid.toRows)
private def box17503_11_gram1793_run32 : Option (Grid 11) := box17503_11_gram1793_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1793_run32_eq : (box17503_11_gram1793_run24.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a8)) = box17503_11_gram1793_run32 := by decide +kernel

private def box17503_11_gram1793_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1793_run32.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a9439052))).map Grid.toRows)
private def box17503_11_gram1793_run40 : Option (Grid 11) := box17503_11_gram1793_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1793_run40_eq : (box17503_11_gram1793_run32.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a9439052)) = box17503_11_gram1793_run40 := by decide +kernel

private def box17503_11_gram1793_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1793_run40.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130))).map Grid.toRows)
private def box17503_11_gram1793_run48 : Option (Grid 11) := box17503_11_gram1793_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1793_run48_eq : (box17503_11_gram1793_run40.bind (run row17503Orientation.signs 8 0x321032a993a82198829591a4a9434381a25182a08490918021809130)) = box17503_11_gram1793_run48 := by decide +kernel

private def box17503_11_gram1793_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1793_run48.bind (run row17503Orientation.signs 6 0x321032a993a82198829591a4))).map Grid.toRows)
private def box17503_11_gram1793_run56 : Option (Grid 11) := box17503_11_gram1793_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1793_run56_eq : (box17503_11_gram1793_run48.bind (run row17503Orientation.signs 6 0x321032a993a82198829591a4)) = box17503_11_gram1793_run56 := by decide +kernel

private theorem box17503_11_gram1793_run : box17503_11_gram1791_right.bind (run row17503Orientation.signs 62 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a851a850a891a451a487a354a37183a94387a184a1a981a38193814381a0818031) = box17503_11_gram1793_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a851a850a891a451a487a354a37183a94387a184a1a981a38193814381a0818031 box17503_11_gram1793_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a851a850a891a451a487a354a37183a943 box17503_11_gram1793_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a8 box17503_11_gram1793_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a9439781 box17503_11_gram1793_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a8 box17503_11_gram1793_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a9439052 box17503_11_gram1793_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a993a82198829591a4a9434381a25182a08490918021809130 box17503_11_gram1793_run48_eq (box17503_11_gram1793_run56_eq)))))))

def box17503_11_gram1793 : Tree 11 := .close 62 0x321032a993a82198829591a4a9434381a25182a08490918021809130213095a882953295a2859285a94390529081a3719271725182a095a875a893a891a451a495a354a392a37183a943978143814081a371a2519031215093a853a851a850a891a451a487a354a37183a94387a184a1a981a38193814381a0818031
private theorem box17503_11_gram1793_checked : box17503_11_gram1793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1791_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1793_run (by decide +kernel)

def box17503_11_gram1791 : Tree 11 := .split 8 0x91a4504354a1a98153a891a891a484a0 1 8 (138831440114157) box17503_11_gram1792 box17503_11_gram1793
private theorem box17503_11_gram1791_checked : box17503_11_gram1791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1787_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1791_run box17503_11_gram1791_left_eq box17503_11_gram1791_right_eq box17503_11_gram1792_checked box17503_11_gram1793_checked

def box17503_11_gram1787 : Tree 11 := .split 14 0x51a454a151a454a151a44381a37151a8718387a184a154a140a1a031 8 10 (-62136645636466) box17503_11_gram1788 box17503_11_gram1791
private theorem box17503_11_gram1787_checked : box17503_11_gram1787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1786_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1787_run box17503_11_gram1787_left_eq box17503_11_gram1787_right_eq box17503_11_gram1788_checked box17503_11_gram1791_checked

private def box17503_11_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1786_right.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271a94184a091a850a891a450a487a3718387a184a154a140a1a981a081a371a031))).map Grid.toRows)
private def box17503_11_gram1794_run0 : Option (Grid 11) := box17503_11_gram1794_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run0_eq : (box17503_11_gram1786_right.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271a94184a091a850a891a450a487a3718387a184a154a140a1a981a081a371a031)) = box17503_11_gram1794_run0 := by decide +kernel

private def box17503_11_gram1794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1794_run0.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271a94184a091a850a891a450a487a37183))).map Grid.toRows)
private def box17503_11_gram1794_run8 : Option (Grid 11) := box17503_11_gram1794_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run8_eq : (box17503_11_gram1794_run0.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271a94184a091a850a891a450a487a37183)) = box17503_11_gram1794_run8 := by decide +kernel

private def box17503_11_gram1794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1794_run8.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271))).map Grid.toRows)
private def box17503_11_gram1794_run16 : Option (Grid 11) := box17503_11_gram1794_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run16_eq : (box17503_11_gram1794_run8.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271)) = box17503_11_gram1794_run16 := by decide +kernel

private def box17503_11_gram1794_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1794_run16.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a943))).map Grid.toRows)
private def box17503_11_gram1794_run24 : Option (Grid 11) := box17503_11_gram1794_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run24_eq : (box17503_11_gram1794_run16.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a943)) = box17503_11_gram1794_run24 := by decide +kernel

private def box17503_11_gram1794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1794_run24.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a371))).map Grid.toRows)
private def box17503_11_gram1794_run32 : Option (Grid 11) := box17503_11_gram1794_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run32_eq : (box17503_11_gram1794_run24.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a371)) = box17503_11_gram1794_run32 := by decide +kernel

private def box17503_11_gram1794_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1794_run32.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a3719031))).map Grid.toRows)
private def box17503_11_gram1794_run40 : Option (Grid 11) := box17503_11_gram1794_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run40_eq : (box17503_11_gram1794_run32.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a3719031)) = box17503_11_gram1794_run40 := by decide +kernel

private def box17503_11_gram1794_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1794_run40.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381))).map Grid.toRows)
private def box17503_11_gram1794_run48 : Option (Grid 11) := box17503_11_gram1794_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run48_eq : (box17503_11_gram1794_run40.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381)) = box17503_11_gram1794_run48 := by decide +kernel

private def box17503_11_gram1794_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1794_run48.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180))).map Grid.toRows)
private def box17503_11_gram1794_run56 : Option (Grid 11) := box17503_11_gram1794_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run56_eq : (box17503_11_gram1794_run48.bind (run row17503Orientation.signs 8 0x321032a92198829591a4a9434381a27184909180)) = box17503_11_gram1794_run56 := by decide +kernel

private def box17503_11_gram1794_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1794_run56.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_11_gram1794_run64 : Option (Grid 11) := box17503_11_gram1794_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1794_run64_eq : (box17503_11_gram1794_run56.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_11_gram1794_run64 := by decide +kernel

private theorem box17503_11_gram1794_run : box17503_11_gram1786_right.bind (run row17503Orientation.signs 66 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271a94184a091a850a891a450a487a3718387a184a154a140a1a981a081a371a031) = box17503_11_gram1794_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271a94184a091a850a891a450a487a3718387a184a154a140a1a981a081a371a031 box17503_11_gram1794_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271a94184a091a850a891a450a487a37183 box17503_11_gram1794_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271 box17503_11_gram1794_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a943 box17503_11_gram1794_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a371 box17503_11_gram1794_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a3719031 box17503_11_gram1794_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381 box17503_11_gram1794_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a92198829591a4a9434381a27184909180 box17503_11_gram1794_run56_eq (box17503_11_gram1794_run64_eq))))))))

def box17503_11_gram1794 : Tree 11 := .close 66 0x321032a92198829591a4a9434381a27184909180213032a995a893a890a8a94390524381849095a893a892a3a9439052a371903195a893a8a285928591a47183a943a37182a095a893a8a28587a395a37183a94382a093a853a8a94393814381a371a271a94184a091a850a891a450a487a3718387a184a154a140a1a981a081a371a031
private theorem box17503_11_gram1794_checked : box17503_11_gram1794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1786_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1794_run (by decide +kernel)

def box17503_11_gram1786 : Tree 11 := .split 3 0x51a851a48031 1 10 (186899799350856) box17503_11_gram1787 box17503_11_gram1794
private theorem box17503_11_gram1786_checked : box17503_11_gram1786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1770_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1786_run box17503_11_gram1786_left_eq box17503_11_gram1786_right_eq box17503_11_gram1787_checked box17503_11_gram1794_checked

def box17503_11_gram1770 : Tree 11 := .split 0 0x0 1 8 (126722505192529) box17503_11_gram1771 box17503_11_gram1786
theorem box17503_11_gram1770_checked : box17503_11_gram1770.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1754_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1770_run box17503_11_gram1770_left_eq box17503_11_gram1770_right_eq box17503_11_gram1771_checked box17503_11_gram1786_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
