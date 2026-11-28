module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram724_run : box17503_8_gram723_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram723_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram723_left

private def box17503_8_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram723_left 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram724_left : Option (Grid 11) := box17503_8_gram724_leftRows.map Grid.ofRows
private theorem box17503_8_gram724_left_eq : splitChild? row17503Orientation.signs box17503_8_gram723_left 0 0 8 10 (-109726581454584) false = box17503_8_gram724_left := by decide +kernel

private def box17503_8_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram723_left 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram724_right : Option (Grid 11) := box17503_8_gram724_rightRows.map Grid.ofRows
private theorem box17503_8_gram724_right_eq : splitChild? row17503Orientation.signs box17503_8_gram723_left 0 0 8 10 (-109726581454584) true = box17503_8_gram724_right := by decide +kernel

private def box17503_8_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram724_left.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_8_gram725_run0 : Option (Grid 11) := box17503_8_gram725_run0Rows.map Grid.ofRows
private theorem box17503_8_gram725_run0_eq : (box17503_8_gram724_left.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_8_gram725_run0 := by decide +kernel

private theorem box17503_8_gram725_run : box17503_8_gram724_left.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_8_gram725_run0 :=
  box17503_8_gram725_run0_eq

private def box17503_8_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram725_run0 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram725_left : Option (Grid 11) := box17503_8_gram725_leftRows.map Grid.ofRows
private theorem box17503_8_gram725_left_eq : splitChild? row17503Orientation.signs box17503_8_gram725_run0 0 0 1 10 (109726581454583) false = box17503_8_gram725_left := by decide +kernel

private def box17503_8_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram725_run0 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram725_right : Option (Grid 11) := box17503_8_gram725_rightRows.map Grid.ofRows
private theorem box17503_8_gram725_right_eq : splitChild? row17503Orientation.signs box17503_8_gram725_run0 0 0 1 10 (109726581454583) true = box17503_8_gram725_right := by decide +kernel

private def box17503_8_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram725_left.bind (run row17503Orientation.signs 3 0xa031a381a941))).map Grid.toRows)
private def box17503_8_gram726_run0 : Option (Grid 11) := box17503_8_gram726_run0Rows.map Grid.ofRows
private theorem box17503_8_gram726_run0_eq : (box17503_8_gram725_left.bind (run row17503Orientation.signs 3 0xa031a381a941)) = box17503_8_gram726_run0 := by decide +kernel

private theorem box17503_8_gram726_run : box17503_8_gram725_left.bind (run row17503Orientation.signs 3 0xa031a381a941) = box17503_8_gram726_run0 :=
  box17503_8_gram726_run0_eq

private def box17503_8_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram726_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram726_left : Option (Grid 11) := box17503_8_gram726_leftRows.map Grid.ofRows
private theorem box17503_8_gram726_left_eq : splitChild? row17503Orientation.signs box17503_8_gram726_run0 0 0 1 8 (161374410411196) false = box17503_8_gram726_left := by decide +kernel

private def box17503_8_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram726_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram726_right : Option (Grid 11) := box17503_8_gram726_rightRows.map Grid.ofRows
private theorem box17503_8_gram726_right_eq : splitChild? row17503Orientation.signs box17503_8_gram726_run0 0 0 1 8 (161374410411196) true = box17503_8_gram726_right := by decide +kernel

private def box17503_8_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram726_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a021a0a980a251215075a851a850a89184908487a384a190a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram727_run0 : Option (Grid 11) := box17503_8_gram727_run0Rows.map Grid.ofRows
private theorem box17503_8_gram727_run0_eq : (box17503_8_gram726_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a021a0a980a251215075a851a850a89184908487a384a190a140a1a381a0818031)) = box17503_8_gram727_run0 := by decide +kernel

private def box17503_8_gram727_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram727_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a021a0a980a251215075a851a850a89184))).map Grid.toRows)
private def box17503_8_gram727_run8 : Option (Grid 11) := box17503_8_gram727_run8Rows.map Grid.ofRows
private theorem box17503_8_gram727_run8_eq : (box17503_8_gram727_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a021a0a980a251215075a851a850a89184)) = box17503_8_gram727_run8 := by decide +kernel

private def box17503_8_gram727_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram727_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a0))).map Grid.toRows)
private def box17503_8_gram727_run16 : Option (Grid 11) := box17503_8_gram727_run16Rows.map Grid.ofRows
private theorem box17503_8_gram727_run16_eq : (box17503_8_gram727_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a1a251725182a0)) = box17503_8_gram727_run16 := by decide +kernel

private def box17503_8_gram727_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram727_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram727_run24 : Option (Grid 11) := box17503_8_gram727_run24Rows.map Grid.ofRows
private theorem box17503_8_gram727_run24_eq : (box17503_8_gram727_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram727_run24 := by decide +kernel

private theorem box17503_8_gram727_run : box17503_8_gram726_left.bind (run row17503Orientation.signs 25 0x21a772969276a28597a192a1a251725182a021a0a980a251215075a851a850a89184908487a384a190a140a1a381a0818031) = box17503_8_gram727_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a772969276a28597a192a1a251725182a021a0a980a251215075a851a850a89184908487a384a190a140a1a381a0818031 box17503_8_gram727_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a772969276a28597a192a1a251725182a021a0a980a251215075a851a850a89184 box17503_8_gram727_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a772969276a28597a192a1a251725182a0 box17503_8_gram727_run16_eq (box17503_8_gram727_run24_eq)))

def box17503_8_gram727 : Tree 11 := .close 25 0x21a772969276a28597a192a1a251725182a021a0a980a251215075a851a850a89184908487a384a190a140a1a381a0818031
private theorem box17503_8_gram727_checked : box17503_8_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram726_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram727_run (by decide +kernel)

private def box17503_8_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram726_right.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_8_gram728_run0 : Option (Grid 11) := box17503_8_gram728_run0Rows.map Grid.ofRows
private theorem box17503_8_gram728_run0_eq : (box17503_8_gram726_right.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031)) = box17503_8_gram728_run0 := by decide +kernel

private def box17503_8_gram728_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram728_run0.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a85198954397a154a190a193814381a081))).map Grid.toRows)
private def box17503_8_gram728_run8 : Option (Grid 11) := box17503_8_gram728_run8Rows.map Grid.ofRows
private theorem box17503_8_gram728_run8_eq : (box17503_8_gram728_run0.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a85198954397a154a190a193814381a081)) = box17503_8_gram728_run8 := by decide +kernel

private def box17503_8_gram728_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram728_run8.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a8))).map Grid.toRows)
private def box17503_8_gram728_run16 : Option (Grid 11) := box17503_8_gram728_run16Rows.map Grid.ofRows
private theorem box17503_8_gram728_run16_eq : (box17503_8_gram728_run8.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a8)) = box17503_8_gram728_run16 := by decide +kernel

private def box17503_8_gram728_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram728_run16.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a0))).map Grid.toRows)
private def box17503_8_gram728_run24 : Option (Grid 11) := box17503_8_gram728_run24Rows.map Grid.ofRows
private theorem box17503_8_gram728_run24_eq : (box17503_8_gram728_run16.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a0)) = box17503_8_gram728_run24 := by decide +kernel

private def box17503_8_gram728_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram728_run24.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1))).map Grid.toRows)
private def box17503_8_gram728_run32 : Option (Grid 11) := box17503_8_gram728_run32Rows.map Grid.ofRows
private theorem box17503_8_gram728_run32_eq : (box17503_8_gram728_run24.bind (run row17503Orientation.signs 8 0x421021a9409890a2a0929052a94191809276905292a142a1)) = box17503_8_gram728_run32 := by decide +kernel

private def box17503_8_gram728_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram728_run32.bind (run row17503Orientation.signs 4 0x421021a9409890a2))).map Grid.toRows)
private def box17503_8_gram728_run40 : Option (Grid 11) := box17503_8_gram728_run40Rows.map Grid.ofRows
private theorem box17503_8_gram728_run40_eq : (box17503_8_gram728_run32.bind (run row17503Orientation.signs 4 0x421021a9409890a2)) = box17503_8_gram728_run40 := by decide +kernel

private theorem box17503_8_gram728_run : box17503_8_gram726_right.bind (run row17503Orientation.signs 44 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031) = box17503_8_gram728_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031 box17503_8_gram728_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a85198954397a154a190a193814381a081 box17503_8_gram728_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a8 box17503_8_gram728_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a0 box17503_8_gram728_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x421021a9409890a2a0929052a94191809276905292a142a1 box17503_8_gram728_run32_eq (box17503_8_gram728_run40_eq)))))

def box17503_8_gram728 : Tree 11 := .close 44 0x421021a9409890a2a0929052a94191809276905292a142a1a251725121a09276a2857251425182a021a0954375a154a19081a25151a850a85198954397a154a190a193814381a081a941a03153a891a851a884a1a3818031
private theorem box17503_8_gram728_checked : box17503_8_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram726_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram728_run (by decide +kernel)

def box17503_8_gram726 : Tree 11 := .split 3 0xa031a381a941 1 8 (161374410411196) box17503_8_gram727 box17503_8_gram728
private theorem box17503_8_gram726_checked : box17503_8_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram725_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram726_run box17503_8_gram726_left_eq box17503_8_gram726_right_eq box17503_8_gram727_checked box17503_8_gram728_checked

private def box17503_8_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram725_right.bind (run row17503Orientation.signs 6 0x54a1a94191a851a891a451a4))).map Grid.toRows)
private def box17503_8_gram729_run0 : Option (Grid 11) := box17503_8_gram729_run0Rows.map Grid.ofRows
private theorem box17503_8_gram729_run0_eq : (box17503_8_gram725_right.bind (run row17503Orientation.signs 6 0x54a1a94191a851a891a451a4)) = box17503_8_gram729_run0 := by decide +kernel

private theorem box17503_8_gram729_run : box17503_8_gram725_right.bind (run row17503Orientation.signs 6 0x54a1a94191a851a891a451a4) = box17503_8_gram729_run0 :=
  box17503_8_gram729_run0_eq

private def box17503_8_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram729_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram729_left : Option (Grid 11) := box17503_8_gram729_leftRows.map Grid.ofRows
private theorem box17503_8_gram729_left_eq : splitChild? row17503Orientation.signs box17503_8_gram729_run0 0 0 1 8 (161374410411196) false = box17503_8_gram729_left := by decide +kernel

private def box17503_8_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram729_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram729_right : Option (Grid 11) := box17503_8_gram729_rightRows.map Grid.ofRows
private theorem box17503_8_gram729_right_eq : splitChild? row17503Orientation.signs box17503_8_gram729_run0 0 0 1 8 (161374410411196) true = box17503_8_gram729_right := by decide +kernel

private def box17503_8_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram729_left.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a190a140a14381a0817451a251a03175a853a851a887a387a184a1a38193818031))).map Grid.toRows)
private def box17503_8_gram730_run0 : Option (Grid 11) := box17503_8_gram730_run0Rows.map Grid.ofRows
private theorem box17503_8_gram730_run0_eq : (box17503_8_gram729_left.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a190a140a14381a0817451a251a03175a853a851a887a387a184a1a38193818031)) = box17503_8_gram730_run0 := by decide +kernel

private def box17503_8_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run0.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a190a140a14381a0817451a251a03175a8))).map Grid.toRows)
private def box17503_8_gram730_run8 : Option (Grid 11) := box17503_8_gram730_run8Rows.map Grid.ofRows
private theorem box17503_8_gram730_run8_eq : (box17503_8_gram730_run0.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a190a140a14381a0817451a251a03175a8)) = box17503_8_gram730_run8 := by decide +kernel

private def box17503_8_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run8.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a1))).map Grid.toRows)
private def box17503_8_gram730_run16 : Option (Grid 11) := box17503_8_gram730_run16Rows.map Grid.ofRows
private theorem box17503_8_gram730_run16_eq : (box17503_8_gram730_run8.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a1)) = box17503_8_gram730_run16 := by decide +kernel

private def box17503_8_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run16.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a285))).map Grid.toRows)
private def box17503_8_gram730_run24 : Option (Grid 11) := box17503_8_gram730_run24Rows.map Grid.ofRows
private theorem box17503_8_gram730_run24_eq : (box17503_8_gram730_run16.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a285)) = box17503_8_gram730_run24 := by decide +kernel

private def box17503_8_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run24.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a0))).map Grid.toRows)
private def box17503_8_gram730_run32 : Option (Grid 11) := box17503_8_gram730_run32Rows.map Grid.ofRows
private theorem box17503_8_gram730_run32_eq : (box17503_8_gram730_run24.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a0)) = box17503_8_gram730_run32 := by decide +kernel

private def box17503_8_gram730_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run32.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251))).map Grid.toRows)
private def box17503_8_gram730_run40 : Option (Grid 11) := box17503_8_gram730_run40Rows.map Grid.ofRows
private theorem box17503_8_gram730_run40_eq : (box17503_8_gram730_run32.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251)) = box17503_8_gram730_run40 := by decide +kernel

private def box17503_8_gram730_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run40.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198))).map Grid.toRows)
private def box17503_8_gram730_run48 : Option (Grid 11) := box17503_8_gram730_run48Rows.map Grid.ofRows
private theorem box17503_8_gram730_run48_eq : (box17503_8_gram730_run40.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198)) = box17503_8_gram730_run48 := by decide +kernel

private def box17503_8_gram730_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run48.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a8519864977296954397629052))).map Grid.toRows)
private def box17503_8_gram730_run56 : Option (Grid 11) := box17503_8_gram730_run56Rows.map Grid.ofRows
private theorem box17503_8_gram730_run56_eq : (box17503_8_gram730_run48.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a8519864977296954397629052)) = box17503_8_gram730_run56 := by decide +kernel

private def box17503_8_gram730_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run56.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941))).map Grid.toRows)
private def box17503_8_gram730_run64 : Option (Grid 11) := box17503_8_gram730_run64Rows.map Grid.ofRows
private theorem box17503_8_gram730_run64_eq : (box17503_8_gram730_run56.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941)) = box17503_8_gram730_run64 := by decide +kernel

private def box17503_8_gram730_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run64.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a2857251))).map Grid.toRows)
private def box17503_8_gram730_run72 : Option (Grid 11) := box17503_8_gram730_run72Rows.map Grid.ofRows
private theorem box17503_8_gram730_run72_eq : (box17503_8_gram730_run64.bind (run row17503Orientation.signs 8 0x321032a921a772969276a28521a492a172a18240213032a94276a2857251)) = box17503_8_gram730_run72 := by decide +kernel

private def box17503_8_gram730_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram730_run72.bind (run row17503Orientation.signs 7 0x321032a921a772969276a28521a4))).map Grid.toRows)
private def box17503_8_gram730_run80 : Option (Grid 11) := box17503_8_gram730_run80Rows.map Grid.ofRows
private theorem box17503_8_gram730_run80_eq : (box17503_8_gram730_run72.bind (run row17503Orientation.signs 7 0x321032a921a772969276a28521a4)) = box17503_8_gram730_run80 := by decide +kernel

private theorem box17503_8_gram730_run : box17503_8_gram729_left.bind (run row17503Orientation.signs 87 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a190a140a14381a0817451a251a03175a853a851a887a387a184a1a38193818031) = box17503_8_gram730_run80 :=
  run_from_eq row17503Orientation.signs 8 79 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a190a140a14381a0817451a251a03175a853a851a887a387a184a1a38193818031 box17503_8_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 71 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a190a140a14381a0817451a251a03175a8 box17503_8_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 63 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a1 box17503_8_gram730_run16_eq (run_from_eq row17503Orientation.signs 8 55 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a285 box17503_8_gram730_run24_eq (run_from_eq row17503Orientation.signs 8 47 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a0 box17503_8_gram730_run32_eq (run_from_eq row17503Orientation.signs 8 39 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251 box17503_8_gram730_run40_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198 box17503_8_gram730_run48_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a8519864977296954397629052 box17503_8_gram730_run56_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941 box17503_8_gram730_run64_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a772969276a28521a492a172a18240213032a94276a2857251 box17503_8_gram730_run72_eq (box17503_8_gram730_run80_eq))))))))))

def box17503_8_gram730 : Tree 11 := .close 87 0x321032a921a772969276a28521a492a172a18240213032a94276a28572518240519864974276976293817251a941918095a851986497729695439762905275a154a192a193817251a94191805198729695439762905254a192a193817251a94191803210905292a142a1a94121a09180a285905292a1425182a021a0a28597a1908182a0a9439543504375a174a190a140a14381a0817451a251a03175a853a851a887a387a184a1a38193818031
private theorem box17503_8_gram730_checked : box17503_8_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram729_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram730_run (by decide +kernel)

private def box17503_8_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram729_right.bind (run row17503Orientation.signs 8 0x5198403195a89543938143819081a941903153a891a884a1a381938184318031))).map Grid.toRows)
private def box17503_8_gram731_run0 : Option (Grid 11) := box17503_8_gram731_run0Rows.map Grid.ofRows
private theorem box17503_8_gram731_run0_eq : (box17503_8_gram729_right.bind (run row17503Orientation.signs 8 0x5198403195a89543938143819081a941903153a891a884a1a381938184318031)) = box17503_8_gram731_run0 := by decide +kernel

private def box17503_8_gram731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram731_run0.bind (run row17503Orientation.signs 8 0x5198403195a89543938143819081a941))).map Grid.toRows)
private def box17503_8_gram731_run8 : Option (Grid 11) := box17503_8_gram731_run8Rows.map Grid.ofRows
private theorem box17503_8_gram731_run8_eq : (box17503_8_gram731_run0.bind (run row17503Orientation.signs 8 0x5198403195a89543938143819081a941)) = box17503_8_gram731_run8 := by decide +kernel

private theorem box17503_8_gram731_run : box17503_8_gram729_right.bind (run row17503Orientation.signs 16 0x5198403195a89543938143819081a941903153a891a884a1a381938184318031) = box17503_8_gram731_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x5198403195a89543938143819081a941903153a891a884a1a381938184318031 box17503_8_gram731_run0_eq (box17503_8_gram731_run8_eq)

private def box17503_8_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram731_run8 0 0 1 10 (116038005602420) false).map Grid.toRows)
private def box17503_8_gram731_left : Option (Grid 11) := box17503_8_gram731_leftRows.map Grid.ofRows
private theorem box17503_8_gram731_left_eq : splitChild? row17503Orientation.signs box17503_8_gram731_run8 0 0 1 10 (116038005602420) false = box17503_8_gram731_left := by decide +kernel

private def box17503_8_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram731_run8 0 0 1 10 (116038005602420) true).map Grid.toRows)
private def box17503_8_gram731_right : Option (Grid 11) := box17503_8_gram731_rightRows.map Grid.ofRows
private theorem box17503_8_gram731_right_eq : splitChild? row17503Orientation.signs box17503_8_gram731_run8 0 0 1 10 (116038005602420) true = box17503_8_gram731_right := by decide +kernel

private def box17503_8_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram731_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a251725121a087a57183504375a154a1a081a251a03195a851a887a587a175a1a381a941))).map Grid.toRows)
private def box17503_8_gram732_run0 : Option (Grid 11) := box17503_8_gram732_run0Rows.map Grid.ofRows
private theorem box17503_8_gram732_run0_eq : (box17503_8_gram731_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a251725121a087a57183504375a154a1a081a251a03195a851a887a587a175a1a381a941)) = box17503_8_gram732_run0 := by decide +kernel

private def box17503_8_gram732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram732_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a251725121a087a57183504375a154a1a081a251))).map Grid.toRows)
private def box17503_8_gram732_run8 : Option (Grid 11) := box17503_8_gram732_run8Rows.map Grid.ofRows
private theorem box17503_8_gram732_run8_eq : (box17503_8_gram732_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a251725121a087a57183504375a154a1a081a251)) = box17503_8_gram732_run8 := by decide +kernel

private def box17503_8_gram732_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram732_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a2517251))).map Grid.toRows)
private def box17503_8_gram732_run16 : Option (Grid 11) := box17503_8_gram732_run16Rows.map Grid.ofRows
private theorem box17503_8_gram732_run16_eq : (box17503_8_gram732_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a2517251)) = box17503_8_gram732_run16 := by decide +kernel

private def box17503_8_gram732_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram732_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a920a210321032a921a99276905297a192a1a251))).map Grid.toRows)
private def box17503_8_gram732_run24 : Option (Grid 11) := box17503_8_gram732_run24Rows.map Grid.ofRows
private theorem box17503_8_gram732_run24_eq : (box17503_8_gram732_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a920a210321032a921a99276905297a192a1a251)) = box17503_8_gram732_run24 := by decide +kernel

private def box17503_8_gram732_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram732_run24.bind (run row17503Orientation.signs 6 0xa941a92191802130a920a210))).map Grid.toRows)
private def box17503_8_gram732_run32 : Option (Grid 11) := box17503_8_gram732_run32Rows.map Grid.ofRows
private theorem box17503_8_gram732_run32_eq : (box17503_8_gram732_run24.bind (run row17503Orientation.signs 6 0xa941a92191802130a920a210)) = box17503_8_gram732_run32 := by decide +kernel

private theorem box17503_8_gram732_run : box17503_8_gram731_left.bind (run row17503Orientation.signs 38 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a251725121a087a57183504375a154a1a081a251a03195a851a887a587a175a1a381a941) = box17503_8_gram732_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a251725121a087a57183504375a154a1a081a251a03195a851a887a587a175a1a381a941 box17503_8_gram732_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a251725121a087a57183504375a154a1a081a251 box17503_8_gram732_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a2517251 box17503_8_gram732_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a92191802130a920a210321032a921a99276905297a192a1a251 box17503_8_gram732_run24_eq (box17503_8_gram732_run32_eq))))

def box17503_8_gram732 : Tree 11 := .close 38 0xa941a92191802130a920a210321032a921a99276905297a192a1a251725121a09276718397a175a1a251725121a087a57183504375a154a1a081a251a03195a851a887a587a175a1a381a941
private theorem box17503_8_gram732_checked : box17503_8_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram731_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram732_run (by decide +kernel)

private def box17503_8_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram731_right.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a175a154a193814381a94153a891a851a8519891a4718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram733_run0 : Option (Grid 11) := box17503_8_gram733_run0Rows.map Grid.ofRows
private theorem box17503_8_gram733_run0_eq : (box17503_8_gram731_right.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a175a154a193814381a94153a891a851a8519891a4718387a184a140a1a381a081)) = box17503_8_gram733_run0 := by decide +kernel

private def box17503_8_gram733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram733_run0.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a175a154a193814381a94153a891a851a8))).map Grid.toRows)
private def box17503_8_gram733_run8 : Option (Grid 11) := box17503_8_gram733_run8Rows.map Grid.ofRows
private theorem box17503_8_gram733_run8_eq : (box17503_8_gram733_run0.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a175a154a193814381a94153a891a851a8)) = box17503_8_gram733_run8 := by decide +kernel

private def box17503_8_gram733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram733_run8.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a1))).map Grid.toRows)
private def box17503_8_gram733_run16 : Option (Grid 11) := box17503_8_gram733_run16Rows.map Grid.ofRows
private theorem box17503_8_gram733_run16_eq : (box17503_8_gram733_run8.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a1)) = box17503_8_gram733_run16 := by decide +kernel

private def box17503_8_gram733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram733_run16.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a251))).map Grid.toRows)
private def box17503_8_gram733_run24 : Option (Grid 11) := box17503_8_gram733_run24Rows.map Grid.ofRows
private theorem box17503_8_gram733_run24_eq : (box17503_8_gram733_run16.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a251)) = box17503_8_gram733_run24 := by decide +kernel

private def box17503_8_gram733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram733_run24.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a19781))).map Grid.toRows)
private def box17503_8_gram733_run32 : Option (Grid 11) := box17503_8_gram733_run32Rows.map Grid.ofRows
private theorem box17503_8_gram733_run32_eq : (box17503_8_gram733_run24.bind (run row17503Orientation.signs 8 0x217661947251649064809180213090763295605297a192a170a19781)) = box17503_8_gram733_run32 := by decide +kernel

private def box17503_8_gram733_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram733_run32.bind (run row17503Orientation.signs 6 0x217661947251649064809180))).map Grid.toRows)
private def box17503_8_gram733_run40 : Option (Grid 11) := box17503_8_gram733_run40Rows.map Grid.ofRows
private theorem box17503_8_gram733_run40_eq : (box17503_8_gram733_run32.bind (run row17503Orientation.signs 6 0x217661947251649064809180)) = box17503_8_gram733_run40 := by decide +kernel

private theorem box17503_8_gram733_run : box17503_8_gram731_right.bind (run row17503Orientation.signs 46 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a175a154a193814381a94153a891a851a8519891a4718387a184a140a1a381a081) = box17503_8_gram733_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a175a154a193814381a94153a891a851a8519891a4718387a184a140a1a381a081 box17503_8_gram733_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a175a154a193814381a94153a891a851a8 box17503_8_gram733_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a1 box17503_8_gram733_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a251 box17503_8_gram733_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x217661947251649064809180213090763295605297a192a170a19781 box17503_8_gram733_run32_eq (box17503_8_gram733_run40_eq)))))

def box17503_8_gram733 : Tree 11 := .close 46 0x217661947251649064809180213090763295605297a192a170a197816571612092766194718350436052a25172514031215064a995a887a5504397a175a154a193814381a94153a891a851a8519891a4718387a184a140a1a381a081
private theorem box17503_8_gram733_checked : box17503_8_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram731_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram733_run (by decide +kernel)

def box17503_8_gram731 : Tree 11 := .split 16 0x5198403195a89543938143819081a941903153a891a884a1a381938184318031 1 10 (116038005602420) box17503_8_gram732 box17503_8_gram733
private theorem box17503_8_gram731_checked : box17503_8_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram729_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram731_run box17503_8_gram731_left_eq box17503_8_gram731_right_eq box17503_8_gram732_checked box17503_8_gram733_checked

def box17503_8_gram729 : Tree 11 := .split 6 0x54a1a94191a851a891a451a4 1 8 (161374410411196) box17503_8_gram730 box17503_8_gram731
private theorem box17503_8_gram729_checked : box17503_8_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram725_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram729_run box17503_8_gram729_left_eq box17503_8_gram729_right_eq box17503_8_gram730_checked box17503_8_gram731_checked

def box17503_8_gram725 : Tree 11 := .split 3 0x9031938191a8 1 10 (109726581454583) box17503_8_gram726 box17503_8_gram729
private theorem box17503_8_gram725_checked : box17503_8_gram725.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram724_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram725_run box17503_8_gram725_left_eq box17503_8_gram725_right_eq box17503_8_gram726_checked box17503_8_gram729_checked

private theorem box17503_8_gram734_run : box17503_8_gram724_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram724_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram724_right

private def box17503_8_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram724_right 0 0 1 10 (109726581454583) false).map Grid.toRows)
private def box17503_8_gram734_left : Option (Grid 11) := box17503_8_gram734_leftRows.map Grid.ofRows
private theorem box17503_8_gram734_left_eq : splitChild? row17503Orientation.signs box17503_8_gram724_right 0 0 1 10 (109726581454583) false = box17503_8_gram734_left := by decide +kernel

private def box17503_8_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram724_right 0 0 1 10 (109726581454583) true).map Grid.toRows)
private def box17503_8_gram734_right : Option (Grid 11) := box17503_8_gram734_rightRows.map Grid.ofRows
private theorem box17503_8_gram734_right_eq : splitChild? row17503Orientation.signs box17503_8_gram724_right 0 0 1 10 (109726581454583) true = box17503_8_gram734_right := by decide +kernel

private def box17503_8_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram734_left.bind (run row17503Orientation.signs 6 0x87a575a1a251a03151a8a381))).map Grid.toRows)
private def box17503_8_gram735_run0 : Option (Grid 11) := box17503_8_gram735_run0Rows.map Grid.ofRows
private theorem box17503_8_gram735_run0_eq : (box17503_8_gram734_left.bind (run row17503Orientation.signs 6 0x87a575a1a251a03151a8a381)) = box17503_8_gram735_run0 := by decide +kernel

private theorem box17503_8_gram735_run : box17503_8_gram734_left.bind (run row17503Orientation.signs 6 0x87a575a1a251a03151a8a381) = box17503_8_gram735_run0 :=
  box17503_8_gram735_run0_eq

private def box17503_8_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram735_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram735_left : Option (Grid 11) := box17503_8_gram735_leftRows.map Grid.ofRows
private theorem box17503_8_gram735_left_eq : splitChild? row17503Orientation.signs box17503_8_gram735_run0 0 0 1 8 (161374410411196) false = box17503_8_gram735_left := by decide +kernel

private def box17503_8_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram735_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram735_right : Option (Grid 11) := box17503_8_gram735_rightRows.map Grid.ofRows
private theorem box17503_8_gram735_right_eq : splitChild? row17503Orientation.signs box17503_8_gram735_run0 0 0 1 8 (161374410411196) true = box17503_8_gram735_right := by decide +kernel

private def box17503_8_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram735_left.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a98197819381438182a021a053a851a8918487a184a1a0818031))).map Grid.toRows)
private def box17503_8_gram736_run0 : Option (Grid 11) := box17503_8_gram736_run0Rows.map Grid.ofRows
private theorem box17503_8_gram736_run0_eq : (box17503_8_gram735_left.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a98197819381438182a021a053a851a8918487a184a1a0818031)) = box17503_8_gram736_run0 := by decide +kernel

private def box17503_8_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram736_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a98197819381438182a0))).map Grid.toRows)
private def box17503_8_gram736_run8 : Option (Grid 11) := box17503_8_gram736_run8Rows.map Grid.ofRows
private theorem box17503_8_gram736_run8_eq : (box17503_8_gram736_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859285954397a154a1a98197819381438182a0)) = box17503_8_gram736_run8 := by decide +kernel

private def box17503_8_gram736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram736_run8.bind (run row17503Orientation.signs 4 0x21a77296a2859285))).map Grid.toRows)
private def box17503_8_gram736_run16 : Option (Grid 11) := box17503_8_gram736_run16Rows.map Grid.ofRows
private theorem box17503_8_gram736_run16_eq : (box17503_8_gram736_run8.bind (run row17503Orientation.signs 4 0x21a77296a2859285)) = box17503_8_gram736_run16 := by decide +kernel

private theorem box17503_8_gram736_run : box17503_8_gram735_left.bind (run row17503Orientation.signs 20 0x21a77296a2859285954397a154a1a98197819381438182a021a053a851a8918487a184a1a0818031) = box17503_8_gram736_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a2859285954397a154a1a98197819381438182a021a053a851a8918487a184a1a0818031 box17503_8_gram736_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a2859285954397a154a1a98197819381438182a0 box17503_8_gram736_run8_eq (box17503_8_gram736_run16_eq))

def box17503_8_gram736 : Tree 11 := .close 20 0x21a77296a2859285954397a154a1a98197819381438182a021a053a851a8918487a184a1a0818031
private theorem box17503_8_gram736_checked : box17503_8_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram735_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram736_run (by decide +kernel)

private def box17503_8_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram735_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a980a285908490a1a94182a091a851a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_8_gram737_run0 : Option (Grid 11) := box17503_8_gram737_run0Rows.map Grid.ofRows
private theorem box17503_8_gram737_run0_eq : (box17503_8_gram735_right.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a980a285908490a1a94182a091a851a890a4918484a140a1a0818031)) = box17503_8_gram737_run0 := by decide +kernel

private def box17503_8_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram737_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a980a285908490a1a94182a0))).map Grid.toRows)
private def box17503_8_gram737_run8 : Option (Grid 11) := box17503_8_gram737_run8Rows.map Grid.ofRows
private theorem box17503_8_gram737_run8_eq : (box17503_8_gram737_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a0a980a285908490a1a94182a0)) = box17503_8_gram737_run8 := by decide +kernel

private def box17503_8_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram737_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a17251))).map Grid.toRows)
private def box17503_8_gram737_run16 : Option (Grid 11) := box17503_8_gram737_run16Rows.map Grid.ofRows
private theorem box17503_8_gram737_run16_eq : (box17503_8_gram737_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a17251)) = box17503_8_gram737_run16 := by decide +kernel

private theorem box17503_8_gram737_run : box17503_8_gram735_right.bind (run row17503Orientation.signs 22 0xa21021a99276a28597a1725182a021a0a980a285908490a1a94182a091a851a890a4918484a140a1a0818031) = box17503_8_gram737_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a28597a1725182a021a0a980a285908490a1a94182a091a851a890a4918484a140a1a0818031 box17503_8_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28597a1725182a021a0a980a285908490a1a94182a0 box17503_8_gram737_run8_eq (box17503_8_gram737_run16_eq))

def box17503_8_gram737 : Tree 11 := .close 22 0xa21021a99276a28597a1725182a021a0a980a285908490a1a94182a091a851a890a4918484a140a1a0818031
private theorem box17503_8_gram737_checked : box17503_8_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram735_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram737_run (by decide +kernel)

def box17503_8_gram735 : Tree 11 := .split 6 0x87a575a1a251a03151a8a381 1 8 (161374410411196) box17503_8_gram736 box17503_8_gram737
private theorem box17503_8_gram735_checked : box17503_8_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram734_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram735_run box17503_8_gram735_left_eq box17503_8_gram735_right_eq box17503_8_gram736_checked box17503_8_gram737_checked

private def box17503_8_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram734_right.bind (run row17503Orientation.signs 6 0x9031938191a891a451a484a1))).map Grid.toRows)
private def box17503_8_gram738_run0 : Option (Grid 11) := box17503_8_gram738_run0Rows.map Grid.ofRows
private theorem box17503_8_gram738_run0_eq : (box17503_8_gram734_right.bind (run row17503Orientation.signs 6 0x9031938191a891a451a484a1)) = box17503_8_gram738_run0 := by decide +kernel

private theorem box17503_8_gram738_run : box17503_8_gram734_right.bind (run row17503Orientation.signs 6 0x9031938191a891a451a484a1) = box17503_8_gram738_run0 :=
  box17503_8_gram738_run0_eq

private def box17503_8_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram738_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram738_left : Option (Grid 11) := box17503_8_gram738_leftRows.map Grid.ofRows
private theorem box17503_8_gram738_left_eq : splitChild? row17503Orientation.signs box17503_8_gram738_run0 0 0 1 8 (161374410411196) false = box17503_8_gram738_left := by decide +kernel

private def box17503_8_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram738_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram738_right : Option (Grid 11) := box17503_8_gram738_rightRows.map Grid.ofRows
private theorem box17503_8_gram738_right_eq : splitChild? row17503Orientation.signs box17503_8_gram738_run0 0 0 1 8 (161374410411196) true = box17503_8_gram738_right := by decide +kernel

private def box17503_8_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram738_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a193814381a251a980215053a851a850a89184904384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_8_gram739_run0 : Option (Grid 11) := box17503_8_gram739_run0Rows.map Grid.ofRows
private theorem box17503_8_gram739_run0_eq : (box17503_8_gram738_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a193814381a251a980215053a851a850a89184904384a140a1a38193814381a0818031)) = box17503_8_gram739_run0 := by decide +kernel

private def box17503_8_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram739_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a193814381a251a980215053a851a850a89184))).map Grid.toRows)
private def box17503_8_gram739_run8 : Option (Grid 11) := box17503_8_gram739_run8Rows.map Grid.ofRows
private theorem box17503_8_gram739_run8_eq : (box17503_8_gram739_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a193814381a251a980215053a851a850a89184)) = box17503_8_gram739_run8 := by decide +kernel

private def box17503_8_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram739_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a19381))).map Grid.toRows)
private def box17503_8_gram739_run16 : Option (Grid 11) := box17503_8_gram739_run16Rows.map Grid.ofRows
private theorem box17503_8_gram739_run16_eq : (box17503_8_gram739_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a19381)) = box17503_8_gram739_run16 := by decide +kernel

private def box17503_8_gram739_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram739_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a17251))).map Grid.toRows)
private def box17503_8_gram739_run24 : Option (Grid 11) := box17503_8_gram739_run24Rows.map Grid.ofRows
private theorem box17503_8_gram739_run24_eq : (box17503_8_gram739_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a17251)) = box17503_8_gram739_run24 := by decide +kernel

private def box17503_8_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram739_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a7))).map Grid.toRows)
private def box17503_8_gram739_run32 : Option (Grid 11) := box17503_8_gram739_run32Rows.map Grid.ofRows
private theorem box17503_8_gram739_run32_eq : (box17503_8_gram739_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a921a92021a921a7)) = box17503_8_gram739_run32 := by decide +kernel

private theorem box17503_8_gram739_run : box17503_8_gram738_left.bind (run row17503Orientation.signs 40 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a193814381a251a980215053a851a850a89184904384a140a1a38193814381a0818031) = box17503_8_gram739_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a193814381a251a980215053a851a850a89184904384a140a1a38193814381a0818031 box17503_8_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a193814381a251a980215053a851a850a89184 box17503_8_gram739_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a19381 box17503_8_gram739_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a17251 box17503_8_gram739_run24_eq (box17503_8_gram739_run32_eq))))

def box17503_8_gram739 : Tree 11 := .close 40 0x976297a192a172a1a921a92021a921a772969276a2859285905297a192a1725182a021a09084a943954375a154a193814381a251a980215053a851a850a89184904384a140a1a38193814381a0818031
private theorem box17503_8_gram739_checked : box17503_8_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram738_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram739_run (by decide +kernel)

private def box17503_8_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram738_right.bind (run row17503Orientation.signs 8 0x82a0954354a14381a081a251a941a03153a851a8a38193818031))).map Grid.toRows)
private def box17503_8_gram740_run0 : Option (Grid 11) := box17503_8_gram740_run0Rows.map Grid.ofRows
private theorem box17503_8_gram740_run0_eq : (box17503_8_gram738_right.bind (run row17503Orientation.signs 8 0x82a0954354a14381a081a251a941a03153a851a8a38193818031)) = box17503_8_gram740_run0 := by decide +kernel

private def box17503_8_gram740_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram740_run0.bind (run row17503Orientation.signs 5 0x82a0954354a14381a081))).map Grid.toRows)
private def box17503_8_gram740_run8 : Option (Grid 11) := box17503_8_gram740_run8Rows.map Grid.ofRows
private theorem box17503_8_gram740_run8_eq : (box17503_8_gram740_run0.bind (run row17503Orientation.signs 5 0x82a0954354a14381a081)) = box17503_8_gram740_run8 := by decide +kernel

private theorem box17503_8_gram740_run : box17503_8_gram738_right.bind (run row17503Orientation.signs 13 0x82a0954354a14381a081a251a941a03153a851a8a38193818031) = box17503_8_gram740_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0954354a14381a081a251a941a03153a851a8a38193818031 box17503_8_gram740_run0_eq (box17503_8_gram740_run8_eq)

private def box17503_8_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram740_run8 0 0 8 10 (-103415157306746) false).map Grid.toRows)
private def box17503_8_gram740_left : Option (Grid 11) := box17503_8_gram740_leftRows.map Grid.ofRows
private theorem box17503_8_gram740_left_eq : splitChild? row17503Orientation.signs box17503_8_gram740_run8 0 0 8 10 (-103415157306746) false = box17503_8_gram740_left := by decide +kernel

private def box17503_8_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram740_run8 0 0 8 10 (-103415157306746) true).map Grid.toRows)
private def box17503_8_gram740_right : Option (Grid 11) := box17503_8_gram740_rightRows.map Grid.ofRows
private theorem box17503_8_gram740_right_eq : splitChild? row17503Orientation.signs box17503_8_gram740_run8 0 0 8 10 (-103415157306746) true = box17503_8_gram740_right := by decide +kernel

private def box17503_8_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram740_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a251725132512130605297a175a154a143813251a94121a053a891a851a850a8a985a28584a1a381a081))).map Grid.toRows)
private def box17503_8_gram741_run0 : Option (Grid 11) := box17503_8_gram741_run0Rows.map Grid.ofRows
private theorem box17503_8_gram741_run0_eq : (box17503_8_gram740_left.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a251725132512130605297a175a154a143813251a94121a053a891a851a850a8a985a28584a1a381a081)) = box17503_8_gram741_run0 := by decide +kernel

private def box17503_8_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram741_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a251725132512130605297a175a154a143813251a94121a053a8))).map Grid.toRows)
private def box17503_8_gram741_run8 : Option (Grid 11) := box17503_8_gram741_run8Rows.map Grid.ofRows
private theorem box17503_8_gram741_run8_eq : (box17503_8_gram741_run0.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a251725132512130605297a175a154a143813251a94121a053a8)) = box17503_8_gram741_run8 := by decide +kernel

private def box17503_8_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram741_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a2517251325121306052))).map Grid.toRows)
private def box17503_8_gram741_run16 : Option (Grid 11) := box17503_8_gram741_run16Rows.map Grid.ofRows
private theorem box17503_8_gram741_run16_eq : (box17503_8_gram741_run8.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a2517251325121306052)) = box17503_8_gram741_run16 := by decide +kernel

private def box17503_8_gram741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram741_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276))).map Grid.toRows)
private def box17503_8_gram741_run24 : Option (Grid 11) := box17503_8_gram741_run24Rows.map Grid.ofRows
private theorem box17503_8_gram741_run24_eq : (box17503_8_gram741_run16.bind (run row17503Orientation.signs 8 0x21766194645391a26592637292a1a2517251325121306120321072969276)) = box17503_8_gram741_run24 := by decide +kernel

private def box17503_8_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram741_run24.bind (run row17503Orientation.signs 7 0x21766194645391a26592637292a1))).map Grid.toRows)
private def box17503_8_gram741_run32 : Option (Grid 11) := box17503_8_gram741_run32Rows.map Grid.ofRows
private theorem box17503_8_gram741_run32_eq : (box17503_8_gram741_run24.bind (run row17503Orientation.signs 7 0x21766194645391a26592637292a1)) = box17503_8_gram741_run32 := by decide +kernel

private theorem box17503_8_gram741_run : box17503_8_gram740_left.bind (run row17503Orientation.signs 39 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a251725132512130605297a175a154a143813251a94121a053a891a851a850a8a985a28584a1a381a081) = box17503_8_gram741_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a251725132512130605297a175a154a143813251a94121a053a891a851a850a8a985a28584a1a381a081 box17503_8_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a251725132512130605297a175a154a143813251a94121a053a8 box17503_8_gram741_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a2517251325121306052 box17503_8_gram741_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21766194645391a26592637292a1a2517251325121306120321072969276 box17503_8_gram741_run24_eq (box17503_8_gram741_run32_eq))))

def box17503_8_gram741 : Tree 11 := .close 39 0x21766194645391a26592637292a1a2517251325121306120321072969276a94392a19381a251725132512130605297a175a154a143813251a94121a053a891a851a850a8a985a28584a1a381a081
private theorem box17503_8_gram741_checked : box17503_8_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram741_run (by decide +kernel)

private def box17503_8_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram740_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1725121a07296a28591a4a94397a175a192a14381a25182a021a091a851a8a985a285a94384a1a381a081))).map Grid.toRows)
private def box17503_8_gram742_run0 : Option (Grid 11) := box17503_8_gram742_run0Rows.map Grid.ofRows
private theorem box17503_8_gram742_run0_eq : (box17503_8_gram740_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1725121a07296a28591a4a94397a175a192a14381a25182a021a091a851a8a985a285a94384a1a381a081)) = box17503_8_gram742_run0 := by decide +kernel

private def box17503_8_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram742_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1725121a07296a28591a4a94397a175a192a14381a25182a021a0))).map Grid.toRows)
private def box17503_8_gram742_run8 : Option (Grid 11) := box17503_8_gram742_run8Rows.map Grid.ofRows
private theorem box17503_8_gram742_run8_eq : (box17503_8_gram742_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1725121a07296a28591a4a94397a175a192a14381a25182a021a0)) = box17503_8_gram742_run8 := by decide +kernel

private def box17503_8_gram742_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram742_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1725121a07296a28591a4))).map Grid.toRows)
private def box17503_8_gram742_run16 : Option (Grid 11) := box17503_8_gram742_run16Rows.map Grid.ofRows
private theorem box17503_8_gram742_run16_eq : (box17503_8_gram742_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1725121a07296a28591a4)) = box17503_8_gram742_run16 := by decide +kernel

private def box17503_8_gram742_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram742_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_8_gram742_run24 : Option (Grid 11) := box17503_8_gram742_run24Rows.map Grid.ofRows
private theorem box17503_8_gram742_run24_eq : (box17503_8_gram742_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_8_gram742_run24 := by decide +kernel

private theorem box17503_8_gram742_run : box17503_8_gram740_right.bind (run row17503Orientation.signs 28 0x21a7219772969276976297a192a1725121a07296a28591a4a94397a175a192a14381a25182a021a091a851a8a985a285a94384a1a381a081) = box17503_8_gram742_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276976297a192a1725121a07296a28591a4a94397a175a192a14381a25182a021a091a851a8a985a285a94384a1a381a081 box17503_8_gram742_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276976297a192a1725121a07296a28591a4a94397a175a192a14381a25182a021a0 box17503_8_gram742_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276976297a192a1725121a07296a28591a4 box17503_8_gram742_run16_eq (box17503_8_gram742_run24_eq)))

def box17503_8_gram742 : Tree 11 := .close 28 0x21a7219772969276976297a192a1725121a07296a28591a4a94397a175a192a14381a25182a021a091a851a8a985a285a94384a1a381a081
private theorem box17503_8_gram742_checked : box17503_8_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram740_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram742_run (by decide +kernel)

def box17503_8_gram740 : Tree 11 := .split 13 0x82a0954354a14381a081a251a941a03153a851a8a38193818031 8 10 (-103415157306746) box17503_8_gram741 box17503_8_gram742
private theorem box17503_8_gram740_checked : box17503_8_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram738_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram740_run box17503_8_gram740_left_eq box17503_8_gram740_right_eq box17503_8_gram741_checked box17503_8_gram742_checked

def box17503_8_gram738 : Tree 11 := .split 6 0x9031938191a891a451a484a1 1 8 (161374410411196) box17503_8_gram739 box17503_8_gram740
private theorem box17503_8_gram738_checked : box17503_8_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram734_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram738_run box17503_8_gram738_left_eq box17503_8_gram738_right_eq box17503_8_gram739_checked box17503_8_gram740_checked

def box17503_8_gram734 : Tree 11 := .split 0 0x0 1 10 (109726581454583) box17503_8_gram735 box17503_8_gram738
private theorem box17503_8_gram734_checked : box17503_8_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram724_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram734_run box17503_8_gram734_left_eq box17503_8_gram734_right_eq box17503_8_gram735_checked box17503_8_gram738_checked

def box17503_8_gram724 : Tree 11 := .split 0 0x0 8 10 (-109726581454584) box17503_8_gram725 box17503_8_gram734
theorem box17503_8_gram724_checked : box17503_8_gram724.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram723_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram724_run box17503_8_gram724_left_eq box17503_8_gram724_right_eq box17503_8_gram725_checked box17503_8_gram734_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
