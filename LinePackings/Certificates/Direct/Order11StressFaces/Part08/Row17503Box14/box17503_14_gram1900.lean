module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_14_gram1900_run : box17503_14_gram1899_left.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1899_left :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1899_left

private def box17503_14_gram1900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1899_left 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram1900_left : Option (Grid 11) := box17503_14_gram1900_leftRows.map Grid.ofRows
private theorem box17503_14_gram1900_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1899_left 0 0 8 10 (-40397740279893) false = box17503_14_gram1900_left := by decide +kernel

private def box17503_14_gram1900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1899_left 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram1900_right : Option (Grid 11) := box17503_14_gram1900_rightRows.map Grid.ofRows
private theorem box17503_14_gram1900_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1899_left 0 0 8 10 (-40397740279893) true = box17503_14_gram1900_right := by decide +kernel

private def box17503_14_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1900_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8))).map Grid.toRows)
private def box17503_14_gram1901_run0 : Option (Grid 11) := box17503_14_gram1901_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1901_run0_eq : (box17503_14_gram1900_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8)) = box17503_14_gram1901_run0 := by decide +kernel

private theorem box17503_14_gram1901_run : box17503_14_gram1900_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8) = box17503_14_gram1901_run0 :=
  box17503_14_gram1901_run0_eq

private def box17503_14_gram1901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1901_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1901_left : Option (Grid 11) := box17503_14_gram1901_leftRows.map Grid.ofRows
private theorem box17503_14_gram1901_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1901_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1901_left := by decide +kernel

private def box17503_14_gram1901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1901_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1901_right : Option (Grid 11) := box17503_14_gram1901_rightRows.map Grid.ofRows
private theorem box17503_14_gram1901_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1901_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1901_right := by decide +kernel

private def box17503_14_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1901_left.bind (run row17503Orientation.signs 8 0x9183938190319184918387a184a193818031))).map Grid.toRows)
private def box17503_14_gram1902_run0 : Option (Grid 11) := box17503_14_gram1902_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1902_run0_eq : (box17503_14_gram1901_left.bind (run row17503Orientation.signs 8 0x9183938190319184918387a184a193818031)) = box17503_14_gram1902_run0 := by decide +kernel

private def box17503_14_gram1902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1902_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram1902_run8 : Option (Grid 11) := box17503_14_gram1902_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1902_run8_eq : (box17503_14_gram1902_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram1902_run8 := by decide +kernel

private theorem box17503_14_gram1902_run : box17503_14_gram1901_left.bind (run row17503Orientation.signs 9 0x9183938190319184918387a184a193818031) = box17503_14_gram1902_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9183938190319184918387a184a193818031 box17503_14_gram1902_run0_eq (box17503_14_gram1902_run8_eq)

private def box17503_14_gram1902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1902_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1902_left : Option (Grid 11) := box17503_14_gram1902_leftRows.map Grid.ofRows
private theorem box17503_14_gram1902_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1902_run8 0 0 1 10 (108203419743134) false = box17503_14_gram1902_left := by decide +kernel

private def box17503_14_gram1902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1902_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1902_right : Option (Grid 11) := box17503_14_gram1902_rightRows.map Grid.ofRows
private theorem box17503_14_gram1902_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1902_run8 0 0 1 10 (108203419743134) true = box17503_14_gram1902_right := by decide +kernel

private def box17503_14_gram1903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1902_left.bind (run row17503Orientation.signs 8 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1903_run0 : Option (Grid 11) := box17503_14_gram1903_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1903_run0_eq : (box17503_14_gram1902_left.bind (run row17503Orientation.signs 8 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a850a8918484a140a1a381a081)) = box17503_14_gram1903_run0 := by decide +kernel

private def box17503_14_gram1903_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1903_run0.bind (run row17503Orientation.signs 8 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a8))).map Grid.toRows)
private def box17503_14_gram1903_run8 : Option (Grid 11) := box17503_14_gram1903_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1903_run8_eq : (box17503_14_gram1903_run0.bind (run row17503Orientation.signs 8 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a8)) = box17503_14_gram1903_run8 := by decide +kernel

private def box17503_14_gram1903_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1903_run8.bind (run row17503Orientation.signs 8 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a941))).map Grid.toRows)
private def box17503_14_gram1903_run16 : Option (Grid 11) := box17503_14_gram1903_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1903_run16_eq : (box17503_14_gram1903_run8.bind (run row17503Orientation.signs 8 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a941)) = box17503_14_gram1903_run16 := by decide +kernel

private def box17503_14_gram1903_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1903_run16.bind (run row17503Orientation.signs 7 0x8094905292a192767285954397a1))).map Grid.toRows)
private def box17503_14_gram1903_run24 : Option (Grid 11) := box17503_14_gram1903_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1903_run24_eq : (box17503_14_gram1903_run16.bind (run row17503Orientation.signs 7 0x8094905292a192767285954397a1)) = box17503_14_gram1903_run24 := by decide +kernel

private theorem box17503_14_gram1903_run : box17503_14_gram1902_left.bind (run row17503Orientation.signs 31 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a850a8918484a140a1a381a081) = box17503_14_gram1903_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a850a8918484a140a1a381a081 box17503_14_gram1903_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a8 box17503_14_gram1903_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a941 box17503_14_gram1903_run16_eq (box17503_14_gram1903_run24_eq)))

def box17503_14_gram1903 : Tree 11 := .close 31 0x8094905292a192767285954397a1a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a850a8918484a140a1a381a081
private theorem box17503_14_gram1903_checked : box17503_14_gram1903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1902_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1903_run (by decide +kernel)

private def box17503_14_gram1904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1902_right.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285a94182a0918375a154a14381a25193a853a851a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1904_run0 : Option (Grid 11) := box17503_14_gram1904_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1904_run0_eq : (box17503_14_gram1902_right.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285a94182a0918375a154a14381a25193a853a851a8918484a140a1a381a081a941)) = box17503_14_gram1904_run0 := by decide +kernel

private def box17503_14_gram1904_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1904_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285a94182a0918375a154a14381a25193a8))).map Grid.toRows)
private def box17503_14_gram1904_run8 : Option (Grid 11) := box17503_14_gram1904_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1904_run8_eq : (box17503_14_gram1904_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285a94182a0918375a154a14381a25193a8)) = box17503_14_gram1904_run8 := by decide +kernel

private def box17503_14_gram1904_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1904_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285))).map Grid.toRows)
private def box17503_14_gram1904_run16 : Option (Grid 11) := box17503_14_gram1904_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1904_run16_eq : (box17503_14_gram1904_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285)) = box17503_14_gram1904_run16 := by decide +kernel

private def box17503_14_gram1904_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1904_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0))).map Grid.toRows)
private def box17503_14_gram1904_run24 : Option (Grid 11) := box17503_14_gram1904_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1904_run24_eq : (box17503_14_gram1904_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0)) = box17503_14_gram1904_run24 := by decide +kernel

private def box17503_14_gram1904_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1904_run24.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a285))).map Grid.toRows)
private def box17503_14_gram1904_run32 : Option (Grid 11) := box17503_14_gram1904_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1904_run32_eq : (box17503_14_gram1904_run24.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a121a0324093a842989276a285)) = box17503_14_gram1904_run32 := by decide +kernel

private def box17503_14_gram1904_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1904_run32.bind (run row17503Orientation.signs 7 0x21a77296a285928521a482944293))).map Grid.toRows)
private def box17503_14_gram1904_run40 : Option (Grid 11) := box17503_14_gram1904_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1904_run40_eq : (box17503_14_gram1904_run32.bind (run row17503Orientation.signs 7 0x21a77296a285928521a482944293)) = box17503_14_gram1904_run40 := by decide +kernel

private theorem box17503_14_gram1904_run : box17503_14_gram1902_right.bind (run row17503Orientation.signs 47 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285a94182a0918375a154a14381a25193a853a851a8918484a140a1a381a081a941) = box17503_14_gram1904_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285a94182a0918375a154a14381a25193a853a851a8918484a140a1a381a081a941 box17503_14_gram1904_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285a94182a0918375a154a14381a25193a8 box17503_14_gram1904_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285 box17503_14_gram1904_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0 box17503_14_gram1904_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a285928521a482944293924342a121a0324093a842989276a285 box17503_14_gram1904_run32_eq (box17503_14_gram1904_run40_eq)))))

def box17503_14_gram1904 : Tree 11 := .close 47 0x21a77296a285928521a482944293924342a121a0324093a842989276a2857251425182a021a097a8a285a94182a0a28592859183954397a182a093a8a285a94182a0918375a154a14381a25193a853a851a8918484a140a1a381a081a941
private theorem box17503_14_gram1904_checked : box17503_14_gram1904.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1902_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1904_run (by decide +kernel)

def box17503_14_gram1902 : Tree 11 := .split 9 0x9183938190319184918387a184a193818031 1 10 (108203419743134) box17503_14_gram1903 box17503_14_gram1904
private theorem box17503_14_gram1902_checked : box17503_14_gram1902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1901_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1902_run box17503_14_gram1902_left_eq box17503_14_gram1902_right_eq box17503_14_gram1903_checked box17503_14_gram1904_checked

private def box17503_14_gram1905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1901_right.bind (run row17503Orientation.signs 8 0x9381903191a89384918484a143818031))).map Grid.toRows)
private def box17503_14_gram1905_run0 : Option (Grid 11) := box17503_14_gram1905_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1905_run0_eq : (box17503_14_gram1901_right.bind (run row17503Orientation.signs 8 0x9381903191a89384918484a143818031)) = box17503_14_gram1905_run0 := by decide +kernel

private theorem box17503_14_gram1905_run : box17503_14_gram1901_right.bind (run row17503Orientation.signs 8 0x9381903191a89384918484a143818031) = box17503_14_gram1905_run0 :=
  box17503_14_gram1905_run0_eq

private def box17503_14_gram1905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1905_run0 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1905_left : Option (Grid 11) := box17503_14_gram1905_leftRows.map Grid.ofRows
private theorem box17503_14_gram1905_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1905_run0 0 0 1 10 (108203419743134) false = box17503_14_gram1905_left := by decide +kernel

private def box17503_14_gram1905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1905_run0 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1905_right : Option (Grid 11) := box17503_14_gram1905_rightRows.map Grid.ofRows
private theorem box17503_14_gram1905_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1905_run0 0 0 1 10 (108203419743134) true = box17503_14_gram1905_right := by decide +kernel

private def box17503_14_gram1906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1905_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a175a1a94151a89184918387a184a1a381))).map Grid.toRows)
private def box17503_14_gram1906_run0 : Option (Grid 11) := box17503_14_gram1906_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1906_run0_eq : (box17503_14_gram1905_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a175a1a94151a89184918387a184a1a381)) = box17503_14_gram1906_run0 := by decide +kernel

private def box17503_14_gram1906_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1906_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a1))).map Grid.toRows)
private def box17503_14_gram1906_run8 : Option (Grid 11) := box17503_14_gram1906_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1906_run8_eq : (box17503_14_gram1906_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a1)) = box17503_14_gram1906_run8 := by decide +kernel

private def box17503_14_gram1906_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1906_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram1906_run16 : Option (Grid 11) := box17503_14_gram1906_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1906_run16_eq : (box17503_14_gram1906_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram1906_run16 := by decide +kernel

private theorem box17503_14_gram1906_run : box17503_14_gram1905_left.bind (run row17503Orientation.signs 17 0x918393a8a941918393a8a941918393a897a175a1a94151a89184918387a184a1a381) = box17503_14_gram1906_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a8a941918393a897a175a1a94151a89184918387a184a1a381 box17503_14_gram1906_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a8a941918393a897a1 box17503_14_gram1906_run8_eq (box17503_14_gram1906_run16_eq))

private def box17503_14_gram1906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1906_run16 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram1906_left : Option (Grid 11) := box17503_14_gram1906_leftRows.map Grid.ofRows
private theorem box17503_14_gram1906_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1906_run16 0 0 8 10 (-46561892958370) false = box17503_14_gram1906_left := by decide +kernel

private def box17503_14_gram1906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1906_run16 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram1906_right : Option (Grid 11) := box17503_14_gram1906_rightRows.map Grid.ofRows
private theorem box17503_14_gram1906_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1906_run16 0 0 8 10 (-46561892958370) true = box17503_14_gram1906_right := by decide +kernel

private def box17503_14_gram1907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1906_left.bind (run row17503Orientation.signs 8 0x512021a9a29882a77296927692a1a2517251a941215097a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_14_gram1907_run0 : Option (Grid 11) := box17503_14_gram1907_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1907_run0_eq : (box17503_14_gram1906_left.bind (run row17503Orientation.signs 8 0x512021a9a29882a77296927692a1a2517251a941215097a851a850a8918484a1a081a941)) = box17503_14_gram1907_run0 := by decide +kernel

private def box17503_14_gram1907_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1907_run0.bind (run row17503Orientation.signs 8 0x512021a9a29882a77296927692a1a2517251a941))).map Grid.toRows)
private def box17503_14_gram1907_run8 : Option (Grid 11) := box17503_14_gram1907_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1907_run8_eq : (box17503_14_gram1907_run0.bind (run row17503Orientation.signs 8 0x512021a9a29882a77296927692a1a2517251a941)) = box17503_14_gram1907_run8 := by decide +kernel

private def box17503_14_gram1907_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1907_run8.bind (run row17503Orientation.signs 2 0x512021a9))).map Grid.toRows)
private def box17503_14_gram1907_run16 : Option (Grid 11) := box17503_14_gram1907_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1907_run16_eq : (box17503_14_gram1907_run8.bind (run row17503Orientation.signs 2 0x512021a9)) = box17503_14_gram1907_run16 := by decide +kernel

private theorem box17503_14_gram1907_run : box17503_14_gram1906_left.bind (run row17503Orientation.signs 18 0x512021a9a29882a77296927692a1a2517251a941215097a851a850a8918484a1a081a941) = box17503_14_gram1907_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x512021a9a29882a77296927692a1a2517251a941215097a851a850a8918484a1a081a941 box17503_14_gram1907_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x512021a9a29882a77296927692a1a2517251a941 box17503_14_gram1907_run8_eq (box17503_14_gram1907_run16_eq))

def box17503_14_gram1907 : Tree 11 := .close 18 0x512021a9a29882a77296927692a1a2517251a941215097a851a850a8918484a1a081a941
private theorem box17503_14_gram1907_checked : box17503_14_gram1907.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1906_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1907_run (by decide +kernel)

private def box17503_14_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1906_right.bind (run row17503Orientation.signs 8 0x512021a99276a2517251a941215097a851a850a8918487a184a1a081))).map Grid.toRows)
private def box17503_14_gram1908_run0 : Option (Grid 11) := box17503_14_gram1908_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1908_run0_eq : (box17503_14_gram1906_right.bind (run row17503Orientation.signs 8 0x512021a99276a2517251a941215097a851a850a8918487a184a1a081)) = box17503_14_gram1908_run0 := by decide +kernel

private def box17503_14_gram1908_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1908_run0.bind (run row17503Orientation.signs 6 0x512021a99276a2517251a941))).map Grid.toRows)
private def box17503_14_gram1908_run8 : Option (Grid 11) := box17503_14_gram1908_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1908_run8_eq : (box17503_14_gram1908_run0.bind (run row17503Orientation.signs 6 0x512021a99276a2517251a941)) = box17503_14_gram1908_run8 := by decide +kernel

private theorem box17503_14_gram1908_run : box17503_14_gram1906_right.bind (run row17503Orientation.signs 14 0x512021a99276a2517251a941215097a851a850a8918487a184a1a081) = box17503_14_gram1908_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a99276a2517251a941215097a851a850a8918487a184a1a081 box17503_14_gram1908_run0_eq (box17503_14_gram1908_run8_eq)

def box17503_14_gram1908 : Tree 11 := .close 14 0x512021a99276a2517251a941215097a851a850a8918487a184a1a081
private theorem box17503_14_gram1908_checked : box17503_14_gram1908.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1906_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1908_run (by decide +kernel)

def box17503_14_gram1906 : Tree 11 := .split 17 0x918393a8a941918393a8a941918393a897a175a1a94151a89184918387a184a1a381 8 10 (-46561892958370) box17503_14_gram1907 box17503_14_gram1908
private theorem box17503_14_gram1906_checked : box17503_14_gram1906.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1905_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1906_run box17503_14_gram1906_left_eq box17503_14_gram1906_right_eq box17503_14_gram1907_checked box17503_14_gram1908_checked

private def box17503_14_gram1909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1905_right.bind (run row17503Orientation.signs 8 0x918393a89543a941918393a897a175a154a14381a94153a851a89184918384a1a381))).map Grid.toRows)
private def box17503_14_gram1909_run0 : Option (Grid 11) := box17503_14_gram1909_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1909_run0_eq : (box17503_14_gram1905_right.bind (run row17503Orientation.signs 8 0x918393a89543a941918393a897a175a154a14381a94153a851a89184918384a1a381)) = box17503_14_gram1909_run0 := by decide +kernel

private def box17503_14_gram1909_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1909_run0.bind (run row17503Orientation.signs 8 0x918393a89543a941918393a897a175a154a1))).map Grid.toRows)
private def box17503_14_gram1909_run8 : Option (Grid 11) := box17503_14_gram1909_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1909_run8_eq : (box17503_14_gram1909_run0.bind (run row17503Orientation.signs 8 0x918393a89543a941918393a897a175a154a1)) = box17503_14_gram1909_run8 := by decide +kernel

private def box17503_14_gram1909_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1909_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_14_gram1909_run16 : Option (Grid 11) := box17503_14_gram1909_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1909_run16_eq : (box17503_14_gram1909_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_14_gram1909_run16 := by decide +kernel

private theorem box17503_14_gram1909_run : box17503_14_gram1905_right.bind (run row17503Orientation.signs 17 0x918393a89543a941918393a897a175a154a14381a94153a851a89184918384a1a381) = box17503_14_gram1909_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a89543a941918393a897a175a154a14381a94153a851a89184918384a1a381 box17503_14_gram1909_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a89543a941918393a897a175a154a1 box17503_14_gram1909_run8_eq (box17503_14_gram1909_run16_eq))

private def box17503_14_gram1909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1909_run16 0 0 8 10 (-46561892958370) false).map Grid.toRows)
private def box17503_14_gram1909_left : Option (Grid 11) := box17503_14_gram1909_leftRows.map Grid.ofRows
private theorem box17503_14_gram1909_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1909_run16 0 0 8 10 (-46561892958370) false = box17503_14_gram1909_left := by decide +kernel

private def box17503_14_gram1909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1909_run16 0 0 8 10 (-46561892958370) true).map Grid.toRows)
private def box17503_14_gram1909_right : Option (Grid 11) := box17503_14_gram1909_rightRows.map Grid.ofRows
private theorem box17503_14_gram1909_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1909_run16 0 0 8 10 (-46561892958370) true = box17503_14_gram1909_right := by decide +kernel

private def box17503_14_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1909_left.bind (run row17503Orientation.signs 8 0x90844093905295a8927692a1a2517251a941215097a893a851a850a8918484a140a1a081a941))).map Grid.toRows)
private def box17503_14_gram1910_run0 : Option (Grid 11) := box17503_14_gram1910_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1910_run0_eq : (box17503_14_gram1909_left.bind (run row17503Orientation.signs 8 0x90844093905295a8927692a1a2517251a941215097a893a851a850a8918484a140a1a081a941)) = box17503_14_gram1910_run0 := by decide +kernel

private def box17503_14_gram1910_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1910_run0.bind (run row17503Orientation.signs 8 0x90844093905295a8927692a1a2517251a941215097a8))).map Grid.toRows)
private def box17503_14_gram1910_run8 : Option (Grid 11) := box17503_14_gram1910_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1910_run8_eq : (box17503_14_gram1910_run0.bind (run row17503Orientation.signs 8 0x90844093905295a8927692a1a2517251a941215097a8)) = box17503_14_gram1910_run8 := by decide +kernel

private def box17503_14_gram1910_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1910_run8.bind (run row17503Orientation.signs 3 0x908440939052))).map Grid.toRows)
private def box17503_14_gram1910_run16 : Option (Grid 11) := box17503_14_gram1910_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1910_run16_eq : (box17503_14_gram1910_run8.bind (run row17503Orientation.signs 3 0x908440939052)) = box17503_14_gram1910_run16 := by decide +kernel

private theorem box17503_14_gram1910_run : box17503_14_gram1909_left.bind (run row17503Orientation.signs 19 0x90844093905295a8927692a1a2517251a941215097a893a851a850a8918484a140a1a081a941) = box17503_14_gram1910_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x90844093905295a8927692a1a2517251a941215097a893a851a850a8918484a140a1a081a941 box17503_14_gram1910_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x90844093905295a8927692a1a2517251a941215097a8 box17503_14_gram1910_run8_eq (box17503_14_gram1910_run16_eq))

def box17503_14_gram1910 : Tree 11 := .close 19 0x90844093905295a8927692a1a2517251a941215097a893a851a850a8918484a140a1a081a941
private theorem box17503_14_gram1910_checked : box17503_14_gram1910.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1909_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1910_run (by decide +kernel)

private def box17503_14_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1909_right.bind (run row17503Orientation.signs 8 0x905295a890a8927692a1a2517251a941215097a851a850a8918487a184a1a081))).map Grid.toRows)
private def box17503_14_gram1911_run0 : Option (Grid 11) := box17503_14_gram1911_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1911_run0_eq : (box17503_14_gram1909_right.bind (run row17503Orientation.signs 8 0x905295a890a8927692a1a2517251a941215097a851a850a8918487a184a1a081)) = box17503_14_gram1911_run0 := by decide +kernel

private def box17503_14_gram1911_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1911_run0.bind (run row17503Orientation.signs 8 0x905295a890a8927692a1a2517251a941))).map Grid.toRows)
private def box17503_14_gram1911_run8 : Option (Grid 11) := box17503_14_gram1911_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1911_run8_eq : (box17503_14_gram1911_run0.bind (run row17503Orientation.signs 8 0x905295a890a8927692a1a2517251a941)) = box17503_14_gram1911_run8 := by decide +kernel

private theorem box17503_14_gram1911_run : box17503_14_gram1909_right.bind (run row17503Orientation.signs 16 0x905295a890a8927692a1a2517251a941215097a851a850a8918487a184a1a081) = box17503_14_gram1911_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x905295a890a8927692a1a2517251a941215097a851a850a8918487a184a1a081 box17503_14_gram1911_run0_eq (box17503_14_gram1911_run8_eq)

def box17503_14_gram1911 : Tree 11 := .close 16 0x905295a890a8927692a1a2517251a941215097a851a850a8918487a184a1a081
private theorem box17503_14_gram1911_checked : box17503_14_gram1911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1909_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1911_run (by decide +kernel)

def box17503_14_gram1909 : Tree 11 := .split 17 0x918393a89543a941918393a897a175a154a14381a94153a851a89184918384a1a381 8 10 (-46561892958370) box17503_14_gram1910 box17503_14_gram1911
private theorem box17503_14_gram1909_checked : box17503_14_gram1909.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1905_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1909_run box17503_14_gram1909_left_eq box17503_14_gram1909_right_eq box17503_14_gram1910_checked box17503_14_gram1911_checked

def box17503_14_gram1905 : Tree 11 := .split 8 0x9381903191a89384918484a143818031 1 10 (108203419743134) box17503_14_gram1906 box17503_14_gram1909
private theorem box17503_14_gram1905_checked : box17503_14_gram1905.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1901_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1905_run box17503_14_gram1905_left_eq box17503_14_gram1905_right_eq box17503_14_gram1906_checked box17503_14_gram1909_checked

def box17503_14_gram1901 : Tree 11 := .split 4 0x87a187a575a151a8 1 8 (188687280159868) box17503_14_gram1902 box17503_14_gram1905
private theorem box17503_14_gram1901_checked : box17503_14_gram1901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1900_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1901_run box17503_14_gram1901_left_eq box17503_14_gram1901_right_eq box17503_14_gram1902_checked box17503_14_gram1905_checked

private def box17503_14_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1900_right.bind (run row17503Orientation.signs 6 0x87a1745187a575a154a151a8))).map Grid.toRows)
private def box17503_14_gram1912_run0 : Option (Grid 11) := box17503_14_gram1912_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1912_run0_eq : (box17503_14_gram1900_right.bind (run row17503Orientation.signs 6 0x87a1745187a575a154a151a8)) = box17503_14_gram1912_run0 := by decide +kernel

private theorem box17503_14_gram1912_run : box17503_14_gram1900_right.bind (run row17503Orientation.signs 6 0x87a1745187a575a154a151a8) = box17503_14_gram1912_run0 :=
  box17503_14_gram1912_run0_eq

private def box17503_14_gram1912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1912_run0 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1912_left : Option (Grid 11) := box17503_14_gram1912_leftRows.map Grid.ofRows
private theorem box17503_14_gram1912_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1912_run0 0 0 1 8 (188687280159868) false = box17503_14_gram1912_left := by decide +kernel

private def box17503_14_gram1912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1912_run0 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1912_right : Option (Grid 11) := box17503_14_gram1912_rightRows.map Grid.ofRows
private theorem box17503_14_gram1912_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1912_run0 0 0 1 8 (188687280159868) true = box17503_14_gram1912_right := by decide +kernel

private def box17503_14_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1912_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94191839781938151a870a89184918387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1913_run0 : Option (Grid 11) := box17503_14_gram1913_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1913_run0_eq : (box17503_14_gram1912_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94191839781938151a870a89184918387a184a1a3819381a0818031)) = box17503_14_gram1913_run0 := by decide +kernel

private def box17503_14_gram1913_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1913_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94191839781938151a870a8))).map Grid.toRows)
private def box17503_14_gram1913_run8 : Option (Grid 11) := box17503_14_gram1913_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1913_run8_eq : (box17503_14_gram1913_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a94191839781938151a870a8)) = box17503_14_gram1913_run8 := by decide +kernel

private def box17503_14_gram1913_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1913_run8.bind (run row17503Orientation.signs 3 0x918393a8a941))).map Grid.toRows)
private def box17503_14_gram1913_run16 : Option (Grid 11) := box17503_14_gram1913_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1913_run16_eq : (box17503_14_gram1913_run8.bind (run row17503Orientation.signs 3 0x918393a8a941)) = box17503_14_gram1913_run16 := by decide +kernel

private theorem box17503_14_gram1913_run : box17503_14_gram1912_left.bind (run row17503Orientation.signs 19 0x918393a8a941918393a8a94191839781938151a870a89184918387a184a1a3819381a0818031) = box17503_14_gram1913_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x918393a8a941918393a8a94191839781938151a870a89184918387a184a1a3819381a0818031 box17503_14_gram1913_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x918393a8a941918393a8a94191839781938151a870a8 box17503_14_gram1913_run8_eq (box17503_14_gram1913_run16_eq))

private def box17503_14_gram1913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1913_run16 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1913_left : Option (Grid 11) := box17503_14_gram1913_leftRows.map Grid.ofRows
private theorem box17503_14_gram1913_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1913_run16 0 0 1 10 (108203419743134) false = box17503_14_gram1913_left := by decide +kernel

private def box17503_14_gram1913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1913_run16 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1913_right : Option (Grid 11) := box17503_14_gram1913_rightRows.map Grid.ofRows
private theorem box17503_14_gram1913_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1913_run16 0 0 1 10 (108203419743134) true = box17503_14_gram1913_right := by decide +kernel

private def box17503_14_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1913_left.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1978143814251a94193a853a871a851a870a8918487a184a154a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1914_run0 : Option (Grid 11) := box17503_14_gram1914_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1914_run0_eq : (box17503_14_gram1913_left.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1978143814251a94193a853a871a851a870a8918487a184a154a1a381a081a941)) = box17503_14_gram1914_run0 := by decide +kernel

private def box17503_14_gram1914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1914_run0.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1978143814251a94193a853a871a851a8))).map Grid.toRows)
private def box17503_14_gram1914_run8 : Option (Grid 11) := box17503_14_gram1914_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1914_run8_eq : (box17503_14_gram1914_run0.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1978143814251a94193a853a871a851a8)) = box17503_14_gram1914_run8 := by decide +kernel

private def box17503_14_gram1914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1914_run8.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1))).map Grid.toRows)
private def box17503_14_gram1914_run16 : Option (Grid 11) := box17503_14_gram1914_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1914_run16_eq : (box17503_14_gram1914_run8.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1)) = box17503_14_gram1914_run16 := by decide +kernel

private def box17503_14_gram1914_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1914_run16.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a9412130))).map Grid.toRows)
private def box17503_14_gram1914_run24 : Option (Grid 11) := box17503_14_gram1914_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1914_run24_eq : (box17503_14_gram1914_run16.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a9412130)) = box17503_14_gram1914_run24 := by decide +kernel

private def box17503_14_gram1914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1914_run24.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a87296))).map Grid.toRows)
private def box17503_14_gram1914_run32 : Option (Grid 11) := box17503_14_gram1914_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1914_run32_eq : (box17503_14_gram1914_run24.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a87296)) = box17503_14_gram1914_run32 := by decide +kernel

private def box17503_14_gram1914_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1914_run32.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276))).map Grid.toRows)
private def box17503_14_gram1914_run40 : Option (Grid 11) := box17503_14_gram1914_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1914_run40_eq : (box17503_14_gram1914_run32.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276)) = box17503_14_gram1914_run40 := by decide +kernel

private def box17503_14_gram1914_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1914_run40.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193))).map Grid.toRows)
private def box17503_14_gram1914_run48 : Option (Grid 11) := box17503_14_gram1914_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1914_run48_eq : (box17503_14_gram1914_run40.bind (run row17503Orientation.signs 8 0x40989076607297627251923121303210729692762193)) = box17503_14_gram1914_run48 := by decide +kernel

private def box17503_14_gram1914_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1914_run48.bind (run row17503Orientation.signs 3 0x409890766072))).map Grid.toRows)
private def box17503_14_gram1914_run56 : Option (Grid 11) := box17503_14_gram1914_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1914_run56_eq : (box17503_14_gram1914_run48.bind (run row17503Orientation.signs 3 0x409890766072)) = box17503_14_gram1914_run56 := by decide +kernel

private theorem box17503_14_gram1914_run : box17503_14_gram1913_left.bind (run row17503Orientation.signs 59 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1978143814251a94193a853a871a851a870a8918487a184a154a1a381a081a941) = box17503_14_gram1914_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1978143814251a94193a853a871a851a870a8918487a184a154a1a381a081a941 box17503_14_gram1914_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1978143814251a94193a853a871a851a8 box17503_14_gram1914_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1 box17503_14_gram1914_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a9412130 box17503_14_gram1914_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a87296 box17503_14_gram1914_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276 box17503_14_gram1914_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x40989076607297627251923121303210729692762193 box17503_14_gram1914_run48_eq (box17503_14_gram1914_run56_eq)))))))

def box17503_14_gram1914 : Tree 11 := .close 59 0x40989076607297627251923121303210729692762193924342513240213097a893a892764276325472514251a9419031213097a872963254918392a140a1a2514251a941213097a893a8a0873254918375a174a154a1978143814251a94193a853a871a851a870a8918487a184a154a1a381a081a941
private theorem box17503_14_gram1914_checked : box17503_14_gram1914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1913_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1914_run (by decide +kernel)

private def box17503_14_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1913_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a891834381a94193a8918484a1a381))).map Grid.toRows)
private def box17503_14_gram1915_run0 : Option (Grid 11) := box17503_14_gram1915_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1915_run0_eq : (box17503_14_gram1913_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a891834381a94193a8918484a1a381)) = box17503_14_gram1915_run0 := by decide +kernel

private def box17503_14_gram1915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1915_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a941))).map Grid.toRows)
private def box17503_14_gram1915_run8 : Option (Grid 11) := box17503_14_gram1915_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1915_run8_eq : (box17503_14_gram1915_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a941)) = box17503_14_gram1915_run8 := by decide +kernel

private def box17503_14_gram1915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1915_run8.bind (run row17503Orientation.signs 7 0x93a89183a94193a89183a94193a8))).map Grid.toRows)
private def box17503_14_gram1915_run16 : Option (Grid 11) := box17503_14_gram1915_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1915_run16_eq : (box17503_14_gram1915_run8.bind (run row17503Orientation.signs 7 0x93a89183a94193a89183a94193a8)) = box17503_14_gram1915_run16 := by decide +kernel

private theorem box17503_14_gram1915_run : box17503_14_gram1913_right.bind (run row17503Orientation.signs 23 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a891834381a94193a8918484a1a381) = box17503_14_gram1915_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a891834381a94193a8918484a1a381 box17503_14_gram1915_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a941 box17503_14_gram1915_run8_eq (box17503_14_gram1915_run16_eq))

private def box17503_14_gram1915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1915_run16 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram1915_left : Option (Grid 11) := box17503_14_gram1915_leftRows.map Grid.ofRows
private theorem box17503_14_gram1915_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1915_run16 0 0 8 10 (-34233587601417) false = box17503_14_gram1915_left := by decide +kernel

private def box17503_14_gram1915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1915_run16 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram1915_right : Option (Grid 11) := box17503_14_gram1915_rightRows.map Grid.ofRows
private theorem box17503_14_gram1915_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1915_run16 0 0 8 10 (-34233587601417) true = box17503_14_gram1915_right := by decide +kernel

private def box17503_14_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1915_left.bind (run row17503Orientation.signs 8 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a871a851a850a8a081))).map Grid.toRows)
private def box17503_14_gram1916_run0 : Option (Grid 11) := box17503_14_gram1916_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1916_run0_eq : (box17503_14_gram1915_left.bind (run row17503Orientation.signs 8 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a871a851a850a8a081)) = box17503_14_gram1916_run0 := by decide +kernel

private def box17503_14_gram1916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1916_run0.bind (run row17503Orientation.signs 8 0x925195212130321021a99276954354a192a1a25172512150))).map Grid.toRows)
private def box17503_14_gram1916_run8 : Option (Grid 11) := box17503_14_gram1916_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1916_run8_eq : (box17503_14_gram1916_run0.bind (run row17503Orientation.signs 8 0x925195212130321021a99276954354a192a1a25172512150)) = box17503_14_gram1916_run8 := by decide +kernel

private def box17503_14_gram1916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1916_run8.bind (run row17503Orientation.signs 4 0x9251952121303210))).map Grid.toRows)
private def box17503_14_gram1916_run16 : Option (Grid 11) := box17503_14_gram1916_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1916_run16_eq : (box17503_14_gram1916_run8.bind (run row17503Orientation.signs 4 0x9251952121303210)) = box17503_14_gram1916_run16 := by decide +kernel

private theorem box17503_14_gram1916_run : box17503_14_gram1915_left.bind (run row17503Orientation.signs 20 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a871a851a850a8a081) = box17503_14_gram1916_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a871a851a850a8a081 box17503_14_gram1916_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x925195212130321021a99276954354a192a1a25172512150 box17503_14_gram1916_run8_eq (box17503_14_gram1916_run16_eq))

def box17503_14_gram1916 : Tree 11 := .close 20 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a871a851a850a8a081
private theorem box17503_14_gram1916_checked : box17503_14_gram1916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1915_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1916_run (by decide +kernel)

private def box17503_14_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1915_right.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a895a875a893a853a871a851a850a84398a0879184918387a184a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1917_run0 : Option (Grid 11) := box17503_14_gram1917_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1917_run0_eq : (box17503_14_gram1915_right.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a895a875a893a853a871a851a850a84398a0879184918387a184a1a381a081a941)) = box17503_14_gram1917_run0 := by decide +kernel

private def box17503_14_gram1917_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1917_run0.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a895a875a893a853a871a851a850a84398))).map Grid.toRows)
private def box17503_14_gram1917_run8 : Option (Grid 11) := box17503_14_gram1917_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1917_run8_eq : (box17503_14_gram1917_run0.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a895a875a893a853a871a851a850a84398)) = box17503_14_gram1917_run8 := by decide +kernel

private def box17503_14_gram1917_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1917_run8.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a8))).map Grid.toRows)
private def box17503_14_gram1917_run16 : Option (Grid 11) := box17503_14_gram1917_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1917_run16_eq : (box17503_14_gram1917_run8.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a8)) = box17503_14_gram1917_run16 := by decide +kernel

private def box17503_14_gram1917_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1917_run16.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183))).map Grid.toRows)
private def box17503_14_gram1917_run24 : Option (Grid 11) := box17503_14_gram1917_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1917_run24_eq : (box17503_14_gram1917_run16.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183)) = box17503_14_gram1917_run24 := by decide +kernel

private def box17503_14_gram1917_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1917_run24.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a9419521))).map Grid.toRows)
private def box17503_14_gram1917_run32 : Option (Grid 11) := box17503_14_gram1917_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1917_run32_eq : (box17503_14_gram1917_run24.bind (run row17503Orientation.signs 8 0x943242a1a2913291a25192514251a9419521)) = box17503_14_gram1917_run32 := by decide +kernel

private def box17503_14_gram1917_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1917_run32.bind (run row17503Orientation.signs 1 0x9432))).map Grid.toRows)
private def box17503_14_gram1917_run40 : Option (Grid 11) := box17503_14_gram1917_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1917_run40_eq : (box17503_14_gram1917_run32.bind (run row17503Orientation.signs 1 0x9432)) = box17503_14_gram1917_run40 := by decide +kernel

private theorem box17503_14_gram1917_run : box17503_14_gram1915_right.bind (run row17503Orientation.signs 41 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a895a875a893a853a871a851a850a84398a0879184918387a184a1a381a081a941) = box17503_14_gram1917_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a895a875a893a853a871a851a850a84398a0879184918387a184a1a381a081a941 box17503_14_gram1917_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a895a875a893a853a871a851a850a84398 box17503_14_gram1917_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a8 box17503_14_gram1917_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183 box17503_14_gram1917_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x943242a1a2913291a25192514251a9419521 box17503_14_gram1917_run32_eq (box17503_14_gram1917_run40_eq)))))

def box17503_14_gram1917 : Tree 11 := .close 41 0x943242a1a2913291a25192514251a941952193212130321021a9a287729692769183954354a192a1a2517251a941215097a895a875a893a853a871a851a850a84398a0879184918387a184a1a381a081a941
private theorem box17503_14_gram1917_checked : box17503_14_gram1917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1915_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1917_run (by decide +kernel)

def box17503_14_gram1915 : Tree 11 := .split 23 0x93a89183a94193a89183a94193a89183a94193a89183a94193a89183a94193a891834381a94193a8918484a1a381 8 10 (-34233587601417) box17503_14_gram1916 box17503_14_gram1917
private theorem box17503_14_gram1915_checked : box17503_14_gram1915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1913_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1915_run box17503_14_gram1915_left_eq box17503_14_gram1915_right_eq box17503_14_gram1916_checked box17503_14_gram1917_checked

def box17503_14_gram1913 : Tree 11 := .split 19 0x918393a8a941918393a8a94191839781938151a870a89184918387a184a1a3819381a0818031 1 10 (108203419743134) box17503_14_gram1914 box17503_14_gram1915
private theorem box17503_14_gram1913_checked : box17503_14_gram1913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1912_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1913_run box17503_14_gram1913_left_eq box17503_14_gram1913_right_eq box17503_14_gram1914_checked box17503_14_gram1915_checked

private def box17503_14_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1912_right.bind (run row17503Orientation.signs 8 0x93819183938190419184918384a18031))).map Grid.toRows)
private def box17503_14_gram1918_run0 : Option (Grid 11) := box17503_14_gram1918_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1918_run0_eq : (box17503_14_gram1912_right.bind (run row17503Orientation.signs 8 0x93819183938190419184918384a18031)) = box17503_14_gram1918_run0 := by decide +kernel

private theorem box17503_14_gram1918_run : box17503_14_gram1912_right.bind (run row17503Orientation.signs 8 0x93819183938190419184918384a18031) = box17503_14_gram1918_run0 :=
  box17503_14_gram1918_run0_eq

private def box17503_14_gram1918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1918_run0 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram1918_left : Option (Grid 11) := box17503_14_gram1918_leftRows.map Grid.ofRows
private theorem box17503_14_gram1918_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1918_run0 0 0 1 10 (108203419743134) false = box17503_14_gram1918_left := by decide +kernel

private def box17503_14_gram1918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1918_run0 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram1918_right : Option (Grid 11) := box17503_14_gram1918_rightRows.map Grid.ofRows
private theorem box17503_14_gram1918_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1918_run0 0 0 1 10 (108203419743134) true = box17503_14_gram1918_right := by decide +kernel

private def box17503_14_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1918_left.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94154a1438193a851a89184918387a184a1a381a941))).map Grid.toRows)
private def box17503_14_gram1919_run0 : Option (Grid 11) := box17503_14_gram1919_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1919_run0_eq : (box17503_14_gram1918_left.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94154a1438193a851a89184918387a184a1a381a941)) = box17503_14_gram1919_run0 := by decide +kernel

private def box17503_14_gram1919_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1919_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94154a14381))).map Grid.toRows)
private def box17503_14_gram1919_run8 : Option (Grid 11) := box17503_14_gram1919_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1919_run8_eq : (box17503_14_gram1919_run0.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89183a94193a89183a94154a14381)) = box17503_14_gram1919_run8 := by decide +kernel

private def box17503_14_gram1919_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1919_run8.bind (run row17503Orientation.signs 6 0x93a89183a94193a89183a941))).map Grid.toRows)
private def box17503_14_gram1919_run16 : Option (Grid 11) := box17503_14_gram1919_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1919_run16_eq : (box17503_14_gram1919_run8.bind (run row17503Orientation.signs 6 0x93a89183a94193a89183a941)) = box17503_14_gram1919_run16 := by decide +kernel

private theorem box17503_14_gram1919_run : box17503_14_gram1918_left.bind (run row17503Orientation.signs 22 0x93a89183a94193a89183a94193a89183a94193a89183a94154a1438193a851a89184918387a184a1a381a941) = box17503_14_gram1919_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a89183a94193a89183a94193a89183a94193a89183a94154a1438193a851a89184918387a184a1a381a941 box17503_14_gram1919_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a89183a94193a89183a94193a89183a94193a89183a94154a14381 box17503_14_gram1919_run8_eq (box17503_14_gram1919_run16_eq))

private def box17503_14_gram1919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1919_run16 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram1919_left : Option (Grid 11) := box17503_14_gram1919_leftRows.map Grid.ofRows
private theorem box17503_14_gram1919_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1919_run16 0 0 8 10 (-34233587601417) false = box17503_14_gram1919_left := by decide +kernel

private def box17503_14_gram1919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1919_run16 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram1919_right : Option (Grid 11) := box17503_14_gram1919_rightRows.map Grid.ofRows
private theorem box17503_14_gram1919_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1919_run16 0 0 8 10 (-34233587601417) true = box17503_14_gram1919_right := by decide +kernel

private def box17503_14_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1919_left.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a2877296927692a1a25172519541215097a875a851a850a8918484a1a081a941))).map Grid.toRows)
private def box17503_14_gram1920_run0 : Option (Grid 11) := box17503_14_gram1920_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1920_run0_eq : (box17503_14_gram1919_left.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a2877296927692a1a25172519541215097a875a851a850a8918484a1a081a941)) = box17503_14_gram1920_run0 := by decide +kernel

private def box17503_14_gram1920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1920_run0.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a2877296927692a1a251725195412150))).map Grid.toRows)
private def box17503_14_gram1920_run8 : Option (Grid 11) := box17503_14_gram1920_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1920_run8_eq : (box17503_14_gram1920_run0.bind (run row17503Orientation.signs 8 0x9251952121305120321021a9a2877296927692a1a251725195412150)) = box17503_14_gram1920_run8 := by decide +kernel

private def box17503_14_gram1920_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1920_run8.bind (run row17503Orientation.signs 6 0x9251952121305120321021a9))).map Grid.toRows)
private def box17503_14_gram1920_run16 : Option (Grid 11) := box17503_14_gram1920_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1920_run16_eq : (box17503_14_gram1920_run8.bind (run row17503Orientation.signs 6 0x9251952121305120321021a9)) = box17503_14_gram1920_run16 := by decide +kernel

private theorem box17503_14_gram1920_run : box17503_14_gram1919_left.bind (run row17503Orientation.signs 22 0x9251952121305120321021a9a2877296927692a1a25172519541215097a875a851a850a8918484a1a081a941) = box17503_14_gram1920_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9251952121305120321021a9a2877296927692a1a25172519541215097a875a851a850a8918484a1a081a941 box17503_14_gram1920_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9251952121305120321021a9a2877296927692a1a251725195412150 box17503_14_gram1920_run8_eq (box17503_14_gram1920_run16_eq))

def box17503_14_gram1920 : Tree 11 := .close 22 0x9251952121305120321021a9a2877296927692a1a25172519541215097a875a851a850a8918484a1a081a941
private theorem box17503_14_gram1920_checked : box17503_14_gram1920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1919_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1920_run (by decide +kernel)

private def box17503_14_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1919_right.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a941215097a893a853a871a851a870a850a843989184918387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram1921_run0 : Option (Grid 11) := box17503_14_gram1921_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1921_run0_eq : (box17503_14_gram1919_right.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a941215097a893a853a871a851a870a850a843989184918387a184a140a1a381a081a941)) = box17503_14_gram1921_run0 := by decide +kernel

private def box17503_14_gram1921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1921_run0.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a941215097a893a853a871a851a870a850a84398))).map Grid.toRows)
private def box17503_14_gram1921_run8 : Option (Grid 11) := box17503_14_gram1921_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1921_run8_eq : (box17503_14_gram1921_run0.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a941215097a893a853a871a851a870a850a84398)) = box17503_14_gram1921_run8 := by decide +kernel

private def box17503_14_gram1921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1921_run8.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a9412150))).map Grid.toRows)
private def box17503_14_gram1921_run16 : Option (Grid 11) := box17503_14_gram1921_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1921_run16_eq : (box17503_14_gram1921_run8.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a9412150)) = box17503_14_gram1921_run16 := by decide +kernel

private def box17503_14_gram1921_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1921_run16.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254))).map Grid.toRows)
private def box17503_14_gram1921_run24 : Option (Grid 11) := box17503_14_gram1921_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1921_run24_eq : (box17503_14_gram1921_run16.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254)) = box17503_14_gram1921_run24 := by decide +kernel

private def box17503_14_gram1921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1921_run24.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251))).map Grid.toRows)
private def box17503_14_gram1921_run32 : Option (Grid 11) := box17503_14_gram1921_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1921_run32_eq : (box17503_14_gram1921_run24.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251)) = box17503_14_gram1921_run32 := by decide +kernel

private def box17503_14_gram1921_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1921_run32.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a2902130))).map Grid.toRows)
private def box17503_14_gram1921_run40 : Option (Grid 11) := box17503_14_gram1921_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1921_run40_eq : (box17503_14_gram1921_run32.bind (run row17503Orientation.signs 8 0x80944093906292a1a251a941a2902130)) = box17503_14_gram1921_run40 := by decide +kernel

private theorem box17503_14_gram1921_run : box17503_14_gram1919_right.bind (run row17503Orientation.signs 48 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a941215097a893a853a871a851a870a850a843989184918387a184a140a1a381a081a941) = box17503_14_gram1921_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a941215097a893a853a871a851a870a850a843989184918387a184a140a1a381a081a941 box17503_14_gram1921_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a941215097a893a853a871a851a870a850a84398 box17503_14_gram1921_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a9412150 box17503_14_gram1921_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254 box17503_14_gram1921_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251 box17503_14_gram1921_run32_eq (box17503_14_gram1921_run40_eq)))))

def box17503_14_gram1921 : Tree 11 := .close 48 0x80944093906292a1a251a941a290213093a891a890a892769076918360727251a9413240213097a893a891a872963254918375a154a192a1a2514251a941215097a893a853a871a851a870a850a843989184918387a184a140a1a381a081a941
private theorem box17503_14_gram1921_checked : box17503_14_gram1921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1919_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1921_run (by decide +kernel)

def box17503_14_gram1919 : Tree 11 := .split 22 0x93a89183a94193a89183a94193a89183a94193a89183a94154a1438193a851a89184918387a184a1a381a941 8 10 (-34233587601417) box17503_14_gram1920 box17503_14_gram1921
private theorem box17503_14_gram1919_checked : box17503_14_gram1919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1918_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1919_run box17503_14_gram1919_left_eq box17503_14_gram1919_right_eq box17503_14_gram1920_checked box17503_14_gram1921_checked

private def box17503_14_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1918_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a854a14381a94151a89184918384a1a381))).map Grid.toRows)
private def box17503_14_gram1922_run0 : Option (Grid 11) := box17503_14_gram1922_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1922_run0_eq : (box17503_14_gram1918_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a854a14381a94151a89184918384a1a381)) = box17503_14_gram1922_run0 := by decide +kernel

private def box17503_14_gram1922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1922_run0.bind (run row17503Orientation.signs 7 0x93a8a941918393a8a941918393a8))).map Grid.toRows)
private def box17503_14_gram1922_run8 : Option (Grid 11) := box17503_14_gram1922_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1922_run8_eq : (box17503_14_gram1922_run0.bind (run row17503Orientation.signs 7 0x93a8a941918393a8a941918393a8)) = box17503_14_gram1922_run8 := by decide +kernel

private theorem box17503_14_gram1922_run : box17503_14_gram1918_right.bind (run row17503Orientation.signs 15 0x93a8a941918393a8a941918393a854a14381a94151a89184918384a1a381) = box17503_14_gram1922_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a941918393a8a941918393a854a14381a94151a89184918384a1a381 box17503_14_gram1922_run0_eq (box17503_14_gram1922_run8_eq)

private def box17503_14_gram1922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1922_run8 0 0 8 10 (-34233587601417) false).map Grid.toRows)
private def box17503_14_gram1922_left : Option (Grid 11) := box17503_14_gram1922_leftRows.map Grid.ofRows
private theorem box17503_14_gram1922_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1922_run8 0 0 8 10 (-34233587601417) false = box17503_14_gram1922_left := by decide +kernel

private def box17503_14_gram1922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1922_run8 0 0 8 10 (-34233587601417) true).map Grid.toRows)
private def box17503_14_gram1922_right : Option (Grid 11) := box17503_14_gram1922_rightRows.map Grid.ofRows
private theorem box17503_14_gram1922_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1922_run8 0 0 8 10 (-34233587601417) true = box17503_14_gram1922_right := by decide +kernel

private def box17503_14_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1922_left.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a14381a2517251215097a875a853a851a890a850a884a1a081))).map Grid.toRows)
private def box17503_14_gram1923_run0 : Option (Grid 11) := box17503_14_gram1923_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1923_run0_eq : (box17503_14_gram1922_left.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a14381a2517251215097a875a853a851a890a850a884a1a081)) = box17503_14_gram1923_run0 := by decide +kernel

private def box17503_14_gram1923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1923_run0.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a14381a25172512150))).map Grid.toRows)
private def box17503_14_gram1923_run8 : Option (Grid 11) := box17503_14_gram1923_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1923_run8_eq : (box17503_14_gram1923_run0.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a14381a25172512150)) = box17503_14_gram1923_run8 := by decide +kernel

private def box17503_14_gram1923_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1923_run8.bind (run row17503Orientation.signs 2 0x905295a8))).map Grid.toRows)
private def box17503_14_gram1923_run16 : Option (Grid 11) := box17503_14_gram1923_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1923_run16_eq : (box17503_14_gram1923_run8.bind (run row17503Orientation.signs 2 0x905295a8)) = box17503_14_gram1923_run16 := by decide +kernel

private theorem box17503_14_gram1923_run : box17503_14_gram1922_left.bind (run row17503Orientation.signs 18 0x905295a89276954354a192a14381a2517251215097a875a853a851a890a850a884a1a081) = box17503_14_gram1923_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905295a89276954354a192a14381a2517251215097a875a853a851a890a850a884a1a081 box17503_14_gram1923_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a89276954354a192a14381a25172512150 box17503_14_gram1923_run8_eq (box17503_14_gram1923_run16_eq))

def box17503_14_gram1923 : Tree 11 := .close 18 0x905295a89276954354a192a14381a2517251215097a875a853a851a890a850a884a1a081
private theorem box17503_14_gram1923_checked : box17503_14_gram1923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1922_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1923_run (by decide +kernel)

private def box17503_14_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1922_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a14251a941215093a853a851a870a850a843989184918387a184a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram1924_run0 : Option (Grid 11) := box17503_14_gram1924_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run0_eq : (box17503_14_gram1922_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a14251a941215093a853a851a870a850a843989184918387a184a140a1a381a081)) = box17503_14_gram1924_run0 := by decide +kernel

private def box17503_14_gram1924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1924_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a14251a941215093a853a851a870a850a8))).map Grid.toRows)
private def box17503_14_gram1924_run8 : Option (Grid 11) := box17503_14_gram1924_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run8_eq : (box17503_14_gram1924_run0.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a14251a941215093a853a851a870a850a8)) = box17503_14_gram1924_run8 := by decide +kernel

private def box17503_14_gram1924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1924_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a1))).map Grid.toRows)
private def box17503_14_gram1924_run16 : Option (Grid 11) := box17503_14_gram1924_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run16_eq : (box17503_14_gram1924_run8.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a1)) = box17503_14_gram1924_run16 := by decide +kernel

private def box17503_14_gram1924_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1924_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240))).map Grid.toRows)
private def box17503_14_gram1924_run24 : Option (Grid 11) := box17503_14_gram1924_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run24_eq : (box17503_14_gram1924_run16.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240)) = box17503_14_gram1924_run24 := by decide +kernel

private def box17503_14_gram1924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1924_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a8))).map Grid.toRows)
private def box17503_14_gram1924_run32 : Option (Grid 11) := box17503_14_gram1924_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run32_eq : (box17503_14_gram1924_run24.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a8)) = box17503_14_gram1924_run32 := by decide +kernel

private def box17503_14_gram1924_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1924_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a872969276))).map Grid.toRows)
private def box17503_14_gram1924_run40 : Option (Grid 11) := box17503_14_gram1924_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run40_eq : (box17503_14_gram1924_run32.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a872969276)) = box17503_14_gram1924_run40 := by decide +kernel

private def box17503_14_gram1924_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1924_run40.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276))).map Grid.toRows)
private def box17503_14_gram1924_run48 : Option (Grid 11) := box17503_14_gram1924_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run48_eq : (box17503_14_gram1924_run40.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276)) = box17503_14_gram1924_run48 := by decide +kernel

private def box17503_14_gram1924_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1924_run48.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a9809580))).map Grid.toRows)
private def box17503_14_gram1924_run56 : Option (Grid 11) := box17503_14_gram1924_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run56_eq : (box17503_14_gram1924_run48.bind (run row17503Orientation.signs 8 0x905292a190a150a1a251a9419541a041a9809580)) = box17503_14_gram1924_run56 := by decide +kernel

private def box17503_14_gram1924_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1924_run56.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_14_gram1924_run64 : Option (Grid 11) := box17503_14_gram1924_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1924_run64_eq : (box17503_14_gram1924_run56.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_14_gram1924_run64 := by decide +kernel

private theorem box17503_14_gram1924_run : box17503_14_gram1922_right.bind (run row17503Orientation.signs 66 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a14251a941215093a853a851a870a850a843989184918387a184a140a1a381a081) = box17503_14_gram1924_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a14251a941215093a853a851a870a850a843989184918387a184a140a1a381a081 box17503_14_gram1924_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a14251a941215093a853a851a870a850a8 box17503_14_gram1924_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a1 box17503_14_gram1924_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240 box17503_14_gram1924_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a8 box17503_14_gram1924_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a872969276 box17503_14_gram1924_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276 box17503_14_gram1924_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a190a150a1a251a9419541a041a9809580 box17503_14_gram1924_run56_eq (box17503_14_gram1924_run64_eq))))))))

def box17503_14_gram1924 : Tree 11 := .close 66 0x905292a190a150a1a251a9419541a041a98095809180215091a890a850a8a09840989276906292a1a271a94197a891a8729692769183607292a1a2517251a941213097a893a891a87296918392434251a9413240213097a893a891a83254918375a154a14251a941215093a853a851a870a850a843989184918387a184a140a1a381a081
private theorem box17503_14_gram1924_checked : box17503_14_gram1924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1922_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1924_run (by decide +kernel)

def box17503_14_gram1922 : Tree 11 := .split 15 0x93a8a941918393a8a941918393a854a14381a94151a89184918384a1a381 8 10 (-34233587601417) box17503_14_gram1923 box17503_14_gram1924
private theorem box17503_14_gram1922_checked : box17503_14_gram1922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1918_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1922_run box17503_14_gram1922_left_eq box17503_14_gram1922_right_eq box17503_14_gram1923_checked box17503_14_gram1924_checked

def box17503_14_gram1918 : Tree 11 := .split 8 0x93819183938190419184918384a18031 1 10 (108203419743134) box17503_14_gram1919 box17503_14_gram1922
private theorem box17503_14_gram1918_checked : box17503_14_gram1918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1912_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1918_run box17503_14_gram1918_left_eq box17503_14_gram1918_right_eq box17503_14_gram1919_checked box17503_14_gram1922_checked

def box17503_14_gram1912 : Tree 11 := .split 6 0x87a1745187a575a154a151a8 1 8 (188687280159868) box17503_14_gram1913 box17503_14_gram1918
private theorem box17503_14_gram1912_checked : box17503_14_gram1912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1900_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1912_run box17503_14_gram1912_left_eq box17503_14_gram1912_right_eq box17503_14_gram1913_checked box17503_14_gram1918_checked

def box17503_14_gram1900 : Tree 11 := .split 0 0x0 8 10 (-40397740279893) box17503_14_gram1901 box17503_14_gram1912
theorem box17503_14_gram1900_checked : box17503_14_gram1900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1899_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1900_run box17503_14_gram1900_left_eq box17503_14_gram1900_right_eq box17503_14_gram1901_checked box17503_14_gram1912_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
